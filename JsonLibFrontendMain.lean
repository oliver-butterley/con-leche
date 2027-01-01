module

public import JsonLibBench

@[expose] public section

open ConLeche ConLeche.Frontend

/-! `json-lib-frontend FILE [ROUNDS [MODE]]`: an exploratory, in-process timing of the front end
(the file read into records, then `prepareD`), with the cursor reader (`cursor`) and
without it (`fast`, the path of fast-ms), alternating which goes first. Each round prints
one line per path, `path round ns`. `MODE` `cursor` or `fast` runs that path alone, for a
profile. Not a controlled measurement. -/

def frontendOnce (path : System.FilePath) (mode : JsonLibBench.Mode) : IO Nat := do
  let prelude ← match Frontend.builtinPreludeE with
    | .ok p => pure p
    | .error _ => throw <| IO.userError "built-in prelude failed"
  let t0 ← IO.monoNanosNow
  let parsed ← JsonLibBench.parseFile path mode
  match parsed with
  | .error (e, line) => throw <| IO.userError s!"parse error at line {line}: {e}"
  | .ok result =>
    let ⟨decls, _, _⟩ := Frontend.prepareD prelude result.decls
    let t1 ← IO.monoNanosNow
    if decls.size == 0 then IO.eprintln "no declarations"
    return t1 - t0

/-- `json-lib-frontend FILE [ROUNDS [MODES]]`: MODES a comma-separated list of `fast`, `cursor`, `derived`, `copy`
(default `cursor,derived`); each round runs every mode, in an order rotated by the round. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | path :: rest =>
    let rounds := (rest.head? >>= String.toNat?).getD 15
    let modes := ((rest[1]?.getD "cursor,derived").splitOn ",").filterMap JsonLibBench.Mode.ofString?
    for r in [:rounds] do
      let k := r % modes.length
      let order := modes.drop k ++ modes.take k
      for mode in order do
        let ns ← frontendOnce path mode
        IO.println s!"{mode.name} {r} {ns}"
    return 0
  | _ =>
    IO.eprintln "usage: json-lib-frontend FILE.ndjson [ROUNDS [MODES]]"
    return 3
