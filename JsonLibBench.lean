module

public import JsonLibSmoke
public import JsonLibDerived
public import ConLeche.Driver.CheckMain
public import JsonLib.Lines
public import ConLeche.Driver.StreamParse

@[expose] public section

open ConLeche
open ConLeche.Frontend

namespace JsonLibBench

abbrev BenchState := Frontend.StateD × ByteArray × Nat × Nat

@[inline] def applyRecord (st : Frontend.StateD) (r : LineRec) (lineNo : Nat) :
    Except (CheckError × Nat) Frontend.StateD :=
  match Frontend.applyLine st r lineNo with
  | .error msg => throw (.invalid msg, lineNo + 1)
  | .ok (.inr verdict) => throw (verdict.toError, lineNo + 1)
  | .ok (.inl st) => pure st

def applyJsonLine (st : Frontend.StateD) (line : ByteArray) (lineNo : Nat) :
    Except (CheckError × Nat) Frontend.StateD := do
  let r ← match JsonLibSmoke.decodeLineWithJsonLib line with
    | some r => pure r
    | none => throw (.invalid "JsonLib line decoder rejected input", lineNo + 1)
  applyRecord st r lineNo

/-- Which reader is tried first on each line: `fast` the document readers only (the path of fast-ms), `hand` the
hand-written cursor, `derived` the derived reader of `JsonLibDerived.Line` in place, `copy` `fromBytes?` of
`JsonLibDerived.Line` on a copy of the line. Each falls back to `applyJsonLine`. -/
inductive Mode
  | fast | hand | derived | copy | hybrid
  deriving BEq, Inhabited

def Mode.name : Mode → String
  | .fast => "fast" | .hand => "cursor" | .derived => "derived" | .copy => "copy" | .hybrid => "hybrid"

def Mode.ofString? : String → Option Mode
  | "fast" => some .fast | "cursor" => some .hand | "derived" => some .derived | "copy" => some .copy | "hybrid" => some .hybrid
  | _ => none

/-- The line of `b` from `start` to `j`: read by the reader of `mode` in place, or, where it gives
up, copied and read by `applyJsonLine`. `fits` is `Cursor.fits` of the buffer. -/
@[inline] def applyLineAt (mode : Mode) (fits : Bool) (st : Frontend.StateD) (b : @& ByteArray) (start j lineNo : Nat) :
    Except (CheckError × Nat) Frontend.StateD :=
  let r := match mode with
    | .hand => JsonLibSmoke.decodeLineCursorAt fits b start j
    | .derived => JsonLibDerived.decodeAt fits b start j
    | .copy => JsonLibDerived.decodeCopy (b.extract start j)
    | .hybrid => JsonLibDerived.Hybrid.decodeAt fits b start j
    | .fast => none
  match r with
  | some r => applyRecord st r lineNo
  | none => applyJsonLine st (b.extract start j) lineNo

/-- Every complete line of `b` from `start`, applied in order; the
incomplete tail is returned. The next newline is found with JsonLib's
`lineEnd`, which the compiled program reads 16 bytes at a time. -/
partial def feedLines (mode : Mode) (fits : Bool) (st : Frontend.StateD) (b : ByteArray) (start lineNo : Nat) :
    Except (CheckError × Nat) (Frontend.StateD × Nat × ByteArray) := do
  let j := JsonLib.Internal.lineEnd b start
  if j < b.size then
    let st ← applyLineAt mode fits st b start j lineNo
    feedLines mode fits st b (j + 1) (lineNo + 1)
  else
    return (st, lineNo, b.extract start b.size)

/-- One chunk, its lines read by the reader of `mode`. -/
def chunkStep (mode : Mode) : BenchState → ByteArray →
    Except (Except (CheckError × Nat) ParseResultD) BenchState
  | (st, carry, lineNo, total), chunk =>
    if total + chunk.size ≥ USize.size then .error (.error Frontend.sizeError)
    else
      let joined := if carry.isEmpty then chunk else carry ++ chunk
      let fits := JsonLib.Internal.Cursor.fits JsonLibSmoke.Cursor.options joined
      match feedLines mode fits st joined 0 lineNo with
      | .error e => .error (.error e)
      | .ok (st, lineNo, carry) => .ok (st, carry, lineNo, total + chunk.size)

def chunkFinish (s : BenchState) : Except (CheckError × Nat) ParseResultD := do
  let (st, carry, lineNo, _) := s
  let st ← if carry.isEmpty then pure st else applyJsonLine st carry lineNo
  return ParseResultD.ofState st

/-- The file read line by line: by the reader of `mode` where it answers (the hand-written cursor by default),
and otherwise by `applyJsonLine`, the path of fast-ms. -/
def parseFile (path : System.FilePath) (mode : Mode := .hand) :
    IO (Except (CheckError × Nat) ParseResultD) :=
  ConLeche.foldChunks path Frontend.chunkSize
    ((Frontend.StateD.init.markLinear, .empty, 0, 0) : BenchState)
    (chunkStep mode) chunkFinish

/-- `upstream`: the file is read by con-leche's own serial stream parse (`parseStreamG` at one job, the
reader of `con-leche --jobs=1`) instead of JsonLib's, in this same binary, so that only the reader
differs between the two modes. -/
def run (path : String) (upstream : Bool := false) (mode : Mode := .hand) : IO UInt8 := do
  let t0 ← IO.monoMsNow
  let prelude ← match Frontend.builtinPreludeE with
    | .ok p => pure p
    | .error _ =>
      IO.eprintln "json-lib-bench: built-in prelude failed"
      return 3
  let parsed ← if upstream then ConLeche.Driver.parseStreamG path 1 else parseFile path mode
  match parsed with
  | .error (e, line) =>
    IO.eprintln s!"json-lib-bench: parse error at line {line}: {e}"
    return e.exitCode
  | .ok result =>
    let ⟨decls, _, _⟩ := Frontend.prepareD prelude result.decls
    let tIndex ← IO.monoMsNow
    let J ← Driver.Jobs.build decls
    let tParse ← IO.monoMsNow
    let verdict ← Driver.checkDeclsIO .verified Cached.maxNatSizeDefault (← IO.getStderr)
      .off t0 tIndex tParse 1 J rfl
    match verdict with
    | .error (e, _) =>
      IO.eprintln s!"json-lib-bench: checker rejected declarations: {e}"
      return e.exitCode
    | .ok _ =>
      IO.println s!"json-lib-bench: accepted {result.decls.size} declarations (--verified)"
      return 0

def runArgs (args : List String) : IO UInt32 := do
  match args with
  | [path] => return (← run path).toUInt32
  | ["--upstream-reader", path] => return (← run path (upstream := true)).toUInt32
  | ["--reader", m, path] =>
    match Mode.ofString? m with
    | some mode => return (← run path (mode := mode)).toUInt32
    | none => IO.eprintln s!"json-lib-bench: unknown reader {m}"; return 3
  | _ =>
    IO.eprintln "usage: json-lib-bench [--upstream-reader | --reader fast|cursor|derived|copy] FILE.ndjson"
    return 3

end JsonLibBench
