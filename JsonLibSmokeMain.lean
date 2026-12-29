module

public import JsonLibSmoke

public section

open ConLeche.Frontend JsonLibSmoke

private def appCase (line : String) (expected : Option LineRec) : Bool :=
  let bytes := line.toUTF8
  let reference := (decodeJsonLibTree bytes).bind decodeLine
  decide (decodeLineWithJsonLib bytes = expected ∧
    reference = expected ∧ decodeLineWithConLeche bytes = expected)

/-- The direct reader, the tree path and the proved scanner give the same
answer, and it is `expected`. -/
private def directCase (line : String) (expected : Option LineRec) : Bool :=
  let bytes := line.toUTF8
  decide (decodeLineWithJsonLib bytes = expected ∧
    decodeLineViaTree bytes = expected ∧ decodeLineWithConLeche bytes = expected)

private def directCases : Array Bool := #[
  directCase "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1}}"
    (some (.expr 4 (.forallE 2 .default 1 3))),
  directCase "{\"lam\":{\"type\":1,\"name\":2,\"body\":3,\"binderInfo\":\"instImplicit\"},\"ie\":4}"
    (some (.expr 4 (.lam 2 .instImplicit 1 3))),
  directCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"\\u0069mplicit\",\"body\":3,\"name\":2,\"type\":1}}"
    (some (.expr 4 (.lam 2 .implicit 1 3))),
  directCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"Default\",\"body\":3,\"name\":2,\"type\":1}}" none,
  directCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2}}" none,
  directCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1,\"type\":1}}" none,
  directCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,-0,2]}}" (some (.expr 5 (.const 7 [1, 0, 2]))),
  directCase "{\"ie\":5,\"const\":{\"us\":[],\"name\":7}}" (some (.expr 5 (.const 7 []))),
  directCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,2.0]}}" none,
  directCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":{}}}" none,
  directCase "{\"ie\":6,\"bvar\":0}" (some (.expr 6 (.bvar 0))),
  directCase "{\"ie\":6,\"sort\":-0}" (some (.expr 6 (.sort 0))),
  directCase "{\"ie\":6,\"sort\":-1}" none,
  directCase "{\"ie\":6,\"sort\":1,\"bvar\":1}" none,
  directCase "{\"in\":6,\"bvar\":1}" none,
  directCase "{\"ie\":6,\"in\":6,\"bvar\":1}" none,
  directCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"type\":3,\"value\":4}}"
    (some (.expr 7 (.letE 2 3 4 1 false))),
  directCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"type\":3,\"value\":4}}"
    (some (.expr 7 (.letE 2 3 4 1 true))),
  directCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":1,\"type\":3,\"value\":4}}" none,
  directCase "{\"ie\":8,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":9}}" (some (.expr 8 (.proj 9 0 5))),
  directCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a\\nb\"}}" (some (.name 3 (.str 1 "a\nb")))
  ,
  directCase "{\"in\":3,\"num\":{\"i\":4,\"pre\":1}}" (some (.name 3 (.num 1 4))),
  directCase "{\"in\":3,\"num\":{\"i\":4,\"pre\":1,\"str\":\"x\"}}" none,
  directCase "{\"il\":2,\"succ\":1}" (some (.level 2 (.succ 1))),
  directCase "{\"il\":2,\"max\":[1,0]}" (some (.level 2 (.max 1 0))),
  directCase "{\"il\":2,\"imax\":[1,0,3]}" none,
  directCase "{\"il\":2,\"param\":4}" (some (.level 2 (.param 4))),
  directCase "{\"il\":2,\"param\":18446744073709551617}" (some (.level 2 (.param 18446744073709551617))),
  directCase "{\"il\":2,\"param\":4,\"extra\":null}" none,
  directCase "{\"il\":2,\"par\\u0061m\":4}" (some (.level 2 (.param 4))),
  directCase "{\"il\":2}" none
]

private def checkCases : IO Unit := do
  for i in [:directCases.size] do
    unless directCases[i]! do
      throw <| IO.userError s!"JsonLib direct decoder guard {i + 1} failed"
  let cases : Array Bool := #[
    decodeLineWithJsonLib "{\"meta\":{}}".toUTF8 == some .header,
    decodeLineWithJsonLib "{\"in\":-0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8 ==
      some (.name 0 (.str 0 "x")),
    decodeLineWithJsonLib "{\"ie\":7,\"natVal\":\"12345678901234567890\"}".toUTF8 ==
      some (.expr 7 (.natVal 12345678901234567890)),
    decodeLineWithJsonLib "{\"ie\":8,\"byteArrayVal\":\"00af10\"}".toUTF8 ==
      some (.expr 8 (.byteArrayVal ⟨#[0x00, 0xAF, 0x10]⟩)),
    decodeLineWithJsonLib "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":3,\"safety\":\"safe\",\"hints\":\"opaque\"}}".toUTF8 ==
      some (.decl (.defn ⟨1, [], 2⟩ 3 .opaque "safe")),
    agrees "{\"in\":-0,\"str\":{\"pre\":0,\"str\":\"x\"}}",
    agrees "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}",
    agrees "{\"in\":1e0,\"str\":{\"pre\":0,\"str\":\"x\"}}",
    agrees "{\"meta\":{},\"meta\":{}}",
    (decodeLineWithJsonLib "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8).isNone,
    (decodeLineWithConLeche "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8).isNone,
    (decodeLineWithJsonLib "{\"meta\":{},\"meta\":{}}".toUTF8).isNone,
    (decodeLineWithConLeche "{\"meta\":{},\"meta\":{}}".toUTF8).isNone,
    agrees "{\"meta\":{\"k\":1,\"k\":2}}",
    decodeLineWithJsonLib "{\"meta\":{\"k\":1,\"k\":2}}".toUTF8 == some .header,
    decodeLineWithConLeche "{\"meta\":{\"k\":1,\"k\":2}}".toUTF8 == some .header,
    appCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}" (some (.expr 3 (.app 1 2))),
    appCase "{\"app\":{\"fn\":1,\"arg\":2},\"ie\":3}" (some (.expr 3 (.app 1 2))),
    appCase "{\"ie\":3,\"app\":{\"arg\":2,\"fn\":1}}" (some (.expr 3 (.app 1 2))),
    appCase "{\"ie\":3,\"app\":{\"fn\":1,\"arg\":2}}" (some (.expr 3 (.app 1 2))),
    appCase "{\"\\u0061pp\":{\"arg\":-0,\"f\\u006e\":18446744073709551616},\"\\u0069e\":0}"
      (some (.expr 0 (.app 18446744073709551616 0))),
    appCase "{\"bvar\":2,\"ie\":3}" (some (.expr 3 (.bvar 2))),
    appCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3,\"\\u0069e\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1,\"\\u0066n\":1},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"arg\":1},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1,\"extra\":0},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3,\"extra\":0}" none,
    appCase "{\"app\":{\"arg\":2},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1}}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":-1},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2.0,\"fn\":1},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1e0},\"ie\":3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":-3}" none,
    appCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3e0}" none,
  ]
  for i in [:cases.size] do
    unless cases[i]! do
      throw <| IO.userError s!"JsonLib decoder guard {i + 1} failed"

def main (args : List String) : IO Unit := do
  checkCases
  JsonLibSmoke.main args
