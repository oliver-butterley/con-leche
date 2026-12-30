module

public import JsonLibBench

@[expose] public section

open ConLeche
open ConLeche.Frontend

/-! Diagnostic: the JsonLib front end (`JsonLibBench.parseFile`) run
repeatedly on one file, so that a sampling profiler sees mostly the
front end. Timings only; nothing here is checked. -/

namespace JsonLibProf

def run (path : String) (n : Nat) : IO UInt32 := do
  let mut times : Array Nat := #[]
  let mut decls := 0
  for _ in [0:n] do
    let t0 ← IO.monoNanosNow
    let r ← JsonLibBench.parseFile path
    let t1 ← IO.monoNanosNow
    decls := match r with | .ok r => r.decls.size | .error _ => 0
    times := times.push (t1 - t0)
  let sorted := times.qsort (· < ·)
  let med := sorted[sorted.size / 2]!
  IO.println s!"decls={decls} runs={n} median-us={med / 1000} min-us={sorted[0]! / 1000}"
  return 0

end JsonLibProf

def main (args : List String) : IO UInt32 := do
  match args with
  | [path, n] => JsonLibProf.run path n.toNat!
  | _ => IO.eprintln "usage: json-lib-prof FILE.ndjson N"; return 3
