module

public import JsonLibSmoke

public section

open ConLeche.Frontend JsonLibSmoke

private def appCase (line : String) (expected : Option LineRec) : Bool :=
  let bytes := line.toUTF8
  let reference := (decodeJsonLibTree bytes).bind decodeLine
  decide (decodeLineWithJsonLib bytes = expected ∧
    reference = expected ∧ decodeLineWithConLeche bytes = expected)

private def checkCases : IO Unit := do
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
