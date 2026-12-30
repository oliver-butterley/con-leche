module

public import JsonLibBench

@[expose] public section

open ConLeche
open ConLeche.Frontend

/-! Diagnostic split of the JsonLib front end into sub-phases, with the
first reader (`JsonLibSmoke.Fast.line?`) as the direct phase.

Each sub-phase runs as its own pass over the whole input and stores its
result, so the passes can be timed separately.  The fused path that
`json-lib-bench` runs (`JsonLibBench.parseFile`) and the proved scanner's
wholesale parse (`Frontend.parseBytes`) are timed too, as totals to compare
the sum against.  Timings only; nothing here is checked. -/

namespace JsonLibSplit

def framing (b : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      out := out.push (b.extract start i)
      start := i + 1
  if start < b.size then out := out.push (b.extract start b.size)
  return out

def jsonParse (ls : Array ByteArray) : Array (Option JsonLib.Doc) :=
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  ls.map fun l => (JsonLib.Doc.parseBytes l options).toOption

def toTree (ds : Array (Option JsonLib.Doc)) : Array (Option ConLeche.Json) :=
  ds.map fun d? => d?.bind fun d => JsonLibSmoke.toConLecheJson d.root

def direct (ds : Array (Option JsonLib.Doc)) : Array (Option LineRec) :=
  ds.map fun d? => d?.bind fun d => JsonLibSmoke.Fast.line? d.root

/-- The first reader's records, with the lines it deferred decoded by the
second reader and then the tree path. -/
def withFallback (ds : Array (Option JsonLib.Doc)) (rs : Array (Option LineRec)) :
    Array (Option LineRec) :=
  (ds.zip rs).map fun (d?, r?) => match r? with
    | some r => some r
    | none => d?.bind fun d => match JsonLibSmoke.Direct.line? d.root with
      | some r => some r
      | none => (JsonLibSmoke.toConLecheJson d.root).bind JsonLibSmoke.decodeConLecheJson

def schema (ts : Array (Option ConLeche.Json)) : Array (Option LineRec) :=
  ts.map fun t? => t?.bind JsonLibSmoke.decodeConLecheJson

def scanner (ls : Array ByteArray) : Array (Option LineRec) :=
  ls.map JsonLibSmoke.decodeLineWithConLeche

def applyAll (rs : Array (Option LineRec)) : Except String StateD := Id.run do
  let mut st := StateD.init.markLinear
  let mut n := 0
  for r? in rs do
    match r? with
    | none => return .error s!"undecoded line {n + 1}"
    | some r =>
      match applyLine st r n with
      | .ok (.inl st') => st := st'
      | .ok (.inr _) => return .error s!"verdict at line {n + 1}"
      | .error m => return .error s!"line {n + 1}: {m}"
    n := n + 1
  return .ok st

def ms (a b : Nat) : String :=
  let us := (b - a) / 1000
  s!"{us / 1000}.{toString (us % 1000 + 1000) |>.drop 1}"

def run (path : String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let prelude ← match Frontend.builtinPreludeE with
    | .ok p => pure p
    | .error _ => throw <| IO.userError "built-in prelude failed"
  let t1 ← IO.monoNanosNow
  let bytes ← IO.FS.readBinFile path
  let t2 ← IO.monoNanosNow
  let ls ← IO.lazyPure fun _ => framing bytes
  let t3 ← IO.monoNanosNow
  let docs ← IO.lazyPure fun _ => jsonParse ls
  let t4 ← IO.monoNanosNow
  let drecs ← IO.lazyPure fun _ => direct docs
  let t5 ← IO.monoNanosNow
  let recs ← IO.lazyPure fun _ => withFallback docs drecs
  let t6 ← IO.monoNanosNow
  let st ← match ← IO.lazyPure fun _ => applyAll recs with
    | .ok st => pure st
    | .error m => throw <| IO.userError m
  let t7 ← IO.monoNanosNow
  let decls := (ParseResultD.ofState st).decls
  let prep ← IO.lazyPure fun _ => Frontend.prepareD prelude decls
  let t8 ← IO.monoNanosNow
  -- references: the proved scanner on the same lines, and the two fused totals
  let srecs ← IO.lazyPure fun _ => scanner ls
  let t9 ← IO.monoNanosNow
  let fused ← JsonLibBench.parseFile path
  let t10 ← IO.monoNanosNow
  let whole ← IO.lazyPure fun _ => Frontend.parseBytes bytes
  let t11 ← IO.monoNanosNow
  let fusedN := match fused with | .ok r => r.decls.size | .error _ => 0
  let wholeN := match whole with | .ok r => r.decls.size | .error _ => 0
  IO.println s!"lines={ls.size} decls={decls.size} prepared={prep.1.size} \
    scanned={(srecs.filter Option.isSome).size} \
    deferred={(drecs.filter Option.isNone).size} fused-decls={fusedN} scanner-decls={wholeN}"
  IO.println s!"split-ms: prelude={ms t0 t1} read={ms t1 t2} framing={ms t2 t3} \
    json-parse={ms t3 t4} direct={ms t4 t5} fallback={ms t5 t6} state={ms t6 t7} \
    prepare={ms t7 t8}"
  IO.println s!"ref-ms: scanner-decode={ms t8 t9} fused-jsonlib-parse={ms t9 t10} \
    scanner-wholesale-parse={ms t10 t11}"
  return 0

end JsonLibSplit

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => JsonLibSplit.run path
  | _ => IO.eprintln "usage: json-lib-split FILE.ndjson"; return 3
