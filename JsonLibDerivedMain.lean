module

public import JsonLibDerived

public section

/-- `json-lib-derived-smoke FILE...`: parity of the derived readers with the proved scanner, on the edge cases and
on every line of each file. -/
def main (args : List String) : IO UInt32 := do
  let bad ← JsonLibDerived.checkEdges
  IO.println s!"edge cases: {JsonLibDerived.edgeLines.length}, diverging: {bad}"
  for arg in args do
    let (n, hand, inPlace, copy) ← JsonLibDerived.checkFile arg
    IO.println s!"{arg}: {n} lines agree; left by: hand-written cursor {hand}, derived in place {inPlace}, fromBytes? {copy}"
  return 0
