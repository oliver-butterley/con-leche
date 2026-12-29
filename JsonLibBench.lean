module

public import JsonLibSmoke
public import ConLeche.Driver.CheckMain
public import JsonLib.Lines

@[expose] public section

open ConLeche
open ConLeche.Frontend

namespace JsonLibBench

abbrev BenchState := Frontend.StateD × ByteArray × Nat × Nat

def applyJsonLine (st : Frontend.StateD) (line : ByteArray) (lineNo : Nat) :
    Except (CheckError × Nat) Frontend.StateD := do
  let r ← match JsonLibSmoke.decodeLineWithJsonLib line with
    | some r => pure r
    | none => throw (.invalid "JsonLib line decoder rejected input", lineNo + 1)
  match Frontend.applyLine st r lineNo with
  | .error msg => throw (.invalid msg, lineNo + 1)
  | .ok (.inr verdict) => throw (verdict.toError, lineNo + 1)
  | .ok (.inl st) => pure st

/-- Every complete line of `b` from `start`, applied in order; the
incomplete tail is returned. The next newline is found with JsonLib's
`lineEnd`, which the compiled program reads 16 bytes at a time. -/
partial def feedLines (st : Frontend.StateD) (b : ByteArray) (start lineNo : Nat) :
    Except (CheckError × Nat) (Frontend.StateD × Nat × ByteArray) := do
  let j := JsonLib.Internal.lineEnd b start
  if j < b.size then
    let st ← applyJsonLine st (b.extract start j) lineNo
    feedLines st b (j + 1) (lineNo + 1)
  else
    return (st, lineNo, b.extract start b.size)

def chunkStep : BenchState → ByteArray →
    Except (Except (CheckError × Nat) ParseResultD) BenchState
  | (st, carry, lineNo, total), chunk =>
    if total + chunk.size ≥ USize.size then .error (.error Frontend.sizeError)
    else
      let joined := if carry.isEmpty then chunk else carry ++ chunk
      match feedLines st joined 0 lineNo with
      | .error e => .error (.error e)
      | .ok (st, lineNo, carry) => .ok (st, carry, lineNo, total + chunk.size)

def chunkFinish (s : BenchState) : Except (CheckError × Nat) ParseResultD := do
  let (st, carry, lineNo, _) := s
  let st ← if carry.isEmpty then pure st else applyJsonLine st carry lineNo
  return ParseResultD.ofState st

def parseFile (path : System.FilePath) : IO (Except (CheckError × Nat) ParseResultD) :=
  ConLeche.foldChunks path Frontend.chunkSize
    ((Frontend.StateD.init.markLinear, .empty, 0, 0) : BenchState)
    chunkStep chunkFinish

def run (path : String) : IO UInt8 := do
  let t0 ← IO.monoMsNow
  let prelude ← match Frontend.builtinPreludeE with
    | .ok p => pure p
    | .error _ =>
      IO.eprintln "json-lib-bench: built-in prelude failed"
      return 3
  let parsed ← parseFile path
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
  | _ =>
    IO.eprintln "usage: json-lib-bench FILE.ndjson"
    return 3

end JsonLibBench
