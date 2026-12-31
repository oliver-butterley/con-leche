module

public import JsonLibSmoke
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

/-- The line of `b` from `start` to `j`: read by the cursor reader in place, or, where it gives
up, copied and read by `applyJsonLine`. -/
@[inline] def applyLineAt (fits : Bool) (st : Frontend.StateD) (b : @& ByteArray) (start j lineNo : Nat) :
    Except (CheckError × Nat) Frontend.StateD :=
  match JsonLibSmoke.decodeLineCursorAt fits b start j with
  | some r => applyRecord st r lineNo
  | none => applyJsonLine st (b.extract start j) lineNo

/-- Every complete line of `b` from `start`, applied in order; the
incomplete tail is returned. The next newline is found with JsonLib's
`lineEnd`, which the compiled program reads 16 bytes at a time. -/
partial def feedLines (fits : Bool) (st : Frontend.StateD) (b : ByteArray) (start lineNo : Nat) :
    Except (CheckError × Nat) (Frontend.StateD × Nat × ByteArray) := do
  let j := JsonLib.Internal.lineEnd b start
  if j < b.size then
    let st ← applyLineAt fits st b start j lineNo
    feedLines fits st b (j + 1) (lineNo + 1)
  else
    return (st, lineNo, b.extract start b.size)

/-- One chunk; the cursor reader is tried on its lines if `cursor`. -/
def chunkStep (cursor : Bool) : BenchState → ByteArray →
    Except (Except (CheckError × Nat) ParseResultD) BenchState
  | (st, carry, lineNo, total), chunk =>
    if total + chunk.size ≥ USize.size then .error (.error Frontend.sizeError)
    else
      let joined := if carry.isEmpty then chunk else carry ++ chunk
      let fits := cursor && JsonLib.Internal.Cursor.fits JsonLibSmoke.Cursor.options joined
      match feedLines fits st joined 0 lineNo with
      | .error e => .error (.error e)
      | .ok (st, lineNo, carry) => .ok (st, carry, lineNo, total + chunk.size)

def chunkFinish (s : BenchState) : Except (CheckError × Nat) ParseResultD := do
  let (st, carry, lineNo, _) := s
  let st ← if carry.isEmpty then pure st else applyJsonLine st carry lineNo
  return ParseResultD.ofState st

/-- The file read line by line: by the cursor reader where it answers if `cursor` (the default),
and otherwise by `applyJsonLine`, the path of fast-ms. -/
def parseFile (path : System.FilePath) (cursor : Bool := true) :
    IO (Except (CheckError × Nat) ParseResultD) :=
  ConLeche.foldChunks path Frontend.chunkSize
    ((Frontend.StateD.init.markLinear, .empty, 0, 0) : BenchState)
    (chunkStep cursor) chunkFinish

/-- `upstream`: the file is read by con-leche's own serial stream parse (`parseStreamG` at one job, the
reader of `con-leche --jobs=1`) instead of JsonLib's, in this same binary, so that only the reader
differs between the two modes. -/
def run (path : String) (upstream : Bool := false) : IO UInt8 := do
  let t0 ← Driver.PhaseCounters.monoMsNow
  let prelude ← match Frontend.builtinPreludeE with
    | .ok p => pure p
    | .error _ =>
      IO.eprintln "json-lib-bench: built-in prelude failed"
      return 3
  let parsed ← if upstream then ConLeche.Driver.parseStreamG path 1 else parseFile path
  match parsed with
  | .error (e, line) =>
    IO.eprintln s!"json-lib-bench: parse error at line {line}: {e}"
    return e.exitCode
  | .ok result =>
    let ⟨decls, _, _⟩ := Frontend.prepareD prelude result.decls
    let tIndex ← Driver.PhaseCounters.monoMsNow
    let J ← Driver.Jobs.build decls
    let tParse ← Driver.PhaseCounters.monoMsNow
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
  | _ =>
    IO.eprintln "usage: json-lib-bench [--upstream-reader] FILE.ndjson"
    return 3

end JsonLibBench
