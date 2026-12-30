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

/-- The JsonLib path, the tree path and the proved scanner give the same
answer; it is a record exactly when `accepted`; and the first reader
(`Fast.line?`) answers exactly when `fast`, with that record. -/
private def fastCase (line : String) (fast accepted : Bool) : Bool :=
  let bytes := line.toUTF8
  let r := decodeLineWithConLeche bytes
  decide (decodeLineWithJsonLib bytes = r ∧ decodeLineViaTree bytes = r) &&
    r.isSome == accepted &&
    (decodeLineFast bytes).isSome == fast &&
    (!fast || decide (decodeLineFast bytes = r))

private def ctorJ : String :=
  "{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1}"
private def recJ : String :=
  "{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],\"name\":5,\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":24}],\"type\":21}"
private def typeJ : String :=
  "{\"all\":[1],\"ctors\":[2],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}"

private def fastCases : Array Bool := #[
  -- the order lean4export writes
  fastCase "{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}" true true,
  fastCase "{\"ie\":3,\"app\":{\"arg\":2,\"fn\":1}}" true true,
  fastCase "{\"forallE\":{\"binderInfo\":\"implicit\",\"body\":3,\"name\":2,\"type\":1},\"ie\":4}" true true,
  fastCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"strictImplicit\",\"body\":3,\"name\":2,\"type\":1}}" true true,
  fastCase "{\"const\":{\"name\":7,\"us\":[1,2]},\"ie\":5}" true true,
  fastCase "{\"bvar\":0,\"ie\":6}" true true,
  fastCase "{\"ie\":6,\"sort\":2}" true true,
  fastCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"type\":3,\"value\":4}}" true true,
  fastCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"type\":3,\"value\":4}}" true true,
  fastCase "{\"ie\":8,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":9}}" true true,
  fastCase "{\"ie\":9,\"natVal\":\"00123456789012345678901234567890\"}" true true,
  fastCase "{\"ie\":9,\"strVal\":\"a\\u00e9\\\"b\"}" true true,
  fastCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"x\\ty\"}}" true true,
  fastCase "{\"in\":3,\"num\":{\"i\":4,\"pre\":1}}" true true,
  fastCase "{\"il\":2,\"succ\":1}" true true,
  fastCase "{\"il\":2,\"max\":[1,0]}" true true,
  fastCase "{\"il\":2,\"imax\":[1,0]}" true true,
  fastCase "{\"il\":2,\"param\":4}" true true,
  fastCase "{\"meta\":{\"exporter\":{\"name\":\"lean4export\"},\"k\":1,\"k\":2}}" false true,
  fastCase "{\"meta\":{\"x\":1.5}}" false false,
  fastCase "{\"meta\":{\"x\":\"\\udc00\"}}" false false,
  fastCase "{\"meta\":{\"\\ud800\":1}}" false false,
  fastCase "{\"m\\u0065ta\":{\"x\":1e0}}" false false,
  fastCase "{\"def\":{\"all\":[1],\"hints\":\"abbrev\",\"levelParams\":[2],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" true true,
  fastCase "{\"def\":{\"all\":[1],\"hints\":{\"regular\":7},\"levelParams\":[],\"name\":1,\"safety\":\"unsafe\",\"type\":3,\"value\":4}}" true true,
  fastCase "{\"def\":{\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" true true,
  fastCase "{\"def\":{\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"partial\",\"type\":3,\"value\":4}}" true true,
  fastCase "{\"thm\":{\"all\":[83],\"levelParams\":[6],\"name\":83,\"type\":377,\"value\":448}}" true true,
  fastCase "{\"thm\":{\"levelParams\":[],\"name\":83,\"type\":377,\"value\":448}}" true true,
  fastCase "{\"opaque\":{\"all\":[1],\"isUnsafe\":true,\"levelParams\":[],\"name\":1,\"type\":2,\"value\":3}}" true true,
  fastCase "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[4],\"name\":1,\"type\":2}}" true true,
  fastCase "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[4,5],\"name\":1,\"type\":2}}" true true,
  fastCase ("{\"inductive\":{\"ctors\":[" ++ ctorJ ++ "],\"recs\":[" ++ recJ ++ "],\"types\":[" ++ typeJ ++ "]}}") true true,
  fastCase ("{\"inductive\":{\"all\":[1],\"ctors\":[],\"isUnsafe\":false,\"recs\":[],\"types\":[" ++ typeJ ++ "]}}") true true,
  fastCase "{\"inductive\":{\"ctors\":[{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1}],\"recs\":[],\"types\":[]}}" true true,
  fastCase "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"hasEta\":false,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":true,\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}" true true,
  -- other orders: deferred, the same record
  fastCase "{\"app\":{\"fn\":1,\"arg\":2},\"ie\":3}" false true,
  fastCase "{\"thm\":{\"name\":83,\"levelParams\":[6],\"type\":377,\"value\":448}}" false true,
  fastCase ("{\"inductive\":{\"types\":[" ++ typeJ ++ "],\"ctors\":[],\"recs\":[]}}") false true,
  fastCase "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"isRec\":false,\"isUnsafe\":false,\"hasEta\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}" false true,
  -- numbers the first reader leaves to the others
  fastCase "{\"ie\":6,\"sort\":-0}" false true,
  fastCase "{\"il\":2,\"param\":1234567890123456789}" false true,
  fastCase "{\"ie\":1234567890123456789,\"bvar\":0}" false true,
  fastCase "{\"il\":2,\"param\":123456789012345678}" true true,
  fastCase "{\"ie\":9,\"natVal\":\"\\u0031\"}" false true,
  fastCase "{\"ie\":4,\"l\\u0061m\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1}}" false true,
  -- not lines
  fastCase "{\"app\":{\"arg\":1,\"arg\":2,\"fn\":3},\"ie\":1}" false false,
  fastCase "{\"app\":{\"arg\":1,\"fn\":3,\"fn\":3},\"ie\":1}" false false,
  fastCase "{\"app\":{\"arg\":1,\"fn\":3},\"ie\":1,\"ie\":1}" false false,
  fastCase "{\"app\":{\"arg\":1,\"fn\":3},\"in\":1}" false false,
  fastCase "{\"ie\":1,\"in\":1}" false false,
  fastCase "{\"ie\":1}" false false,
  fastCase "{}" false false,
  fastCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":0,\"type\":3,\"value\":4}}" false false,
  fastCase "{\"ie\":9,\"natVal\":\"\"}" false false,
  fastCase "{\"ie\":9,\"natVal\":\"12a\"}" false false,
  fastCase "{\"ie\":9,\"natVal\":12}" false false,
  fastCase "{\"il\":2,\"max\":[1]}" false false,
  fastCase "{\"il\":2,\"max\":[1,2,3]}" false false,
  fastCase "{\"def\":{\"hints\":{\"regular\":1,\"regular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" false false,
  fastCase "{\"def\":{\"hints\":\"regular\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" false false,
  fastCase "{\"def\":{\"levelParams\":[],\"name\":1,\"type\":3,\"value\":4}}" false false,
  fastCase "{\"thm\":{\"all\":[1.5],\"levelParams\":[],\"name\":83,\"type\":377,\"value\":448}}" false false,
  fastCase "{\"thm\":{\"levelParams\":[],\"name\":83,\"type\":377,\"value\":448},\"ie\":1}" false false,
  fastCase "{\"axiom\":{\"isUnsafe\":0,\"levelParams\":[],\"name\":1,\"type\":2}}" false false,
  fastCase "{\"inductive\":{\"ctors\":[],\"isUnsafe\":1,\"recs\":[],\"types\":[]}}" false false,
  fastCase "{\"inductive\":{\"ctors\":[1],\"recs\":[],\"types\":[]}}" false false,
  fastCase "{\"meta\":[]}" false false
]

/-- The cursor path (`decodeLineWithCursor`), the JsonLib path and the proved scanner give the
same answer; the cursor reader alone answers exactly when `cursor`, with that record; and it
answers the same on the line inside a larger text, between other lines. -/
private def cursorCaseB (bytes : ByteArray) (cursor : Bool) : Bool :=
  let r := decodeLineWithConLeche bytes
  let c := decodeLineCursor bytes
  let pre := "{\"ie\":1,\"bvar\":0}\n".toUTF8
  let post := "\n{\"ie\":2,\"bvar\":0}\n   \n".toUTF8
  let big := pre ++ bytes ++ post
  let inside := decodeLineCursorAt true big pre.size (pre.size + bytes.size)
  decide (decodeLineWithCursor bytes = r ∧ decodeLineWithJsonLib bytes = r) &&
    c.isSome == cursor && (!cursor || decide (c = r)) && decide (inside = c)

private def cursorCase (line : String) (cursor : Bool) : Bool := cursorCaseB line.toUTF8 cursor

private def cursorCases : Array Bool := #[
  -- lean4export's lines, as in the fixtures
  cursorCase "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}" true,
  cursorCase "{\"il\":1,\"succ\":0}" true,
  cursorCase "{\"ie\":0,\"sort\":1}" true,
  cursorCase "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}" true,
  cursorCase "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1},\"ie\":2}" true,
  cursorCase "{\"lam\":{\"binderInfo\":\"instImplicit\",\"body\":1,\"name\":4,\"type\":1},\"ie\":2}" true,
  cursorCase "{\"ie\":2,\"lam\":{\"binderInfo\":\"implicit\",\"body\":1,\"name\":4,\"type\":1}}" true,
  cursorCase "{\"ie\":2,\"lam\":{\"binderInfo\":\"strictImplicit\",\"body\":1,\"name\":4,\"type\":1}}" true,
  cursorCase "{\"bvar\":0,\"ie\":5}" true,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}" true,
  cursorCase "{\"il\":2,\"param\":6}" true,
  cursorCase "{\"il\":2,\"max\":[1,0]}" true,
  cursorCase "{\"imax\":[1,0],\"il\":2}" true,
  cursorCase "{\"max\":[1,0],\"il\":2}" true,
  cursorCase "{\"param\":6,\"il\":2}" true,
  cursorCase "{\"succ\":6,\"il\":2}" true,
  cursorCase "{\"num\":{\"i\":4,\"pre\":1},\"in\":3}" true,
  cursorCase "{\"str\":{\"pre\":1,\"str\":\"x\"},\"in\":3}" true,
  cursorCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"type\":3,\"value\":4}}" true,
  cursorCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"type\":3,\"value\":4}}" true,
  cursorCase "{\"ie\":8,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":9}}" true,
  cursorCase "{\"natVal\":\"00123456789012345678901234567890\",\"ie\":9}" true,
  cursorCase "{\"ie\":9,\"strVal\":\"a\\u00e9\\\"b\"}" true,
  cursorCase "{\"def\":{\"all\":[1],\"hints\":\"abbrev\",\"levelParams\":[2],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" true,
  cursorCase "{\"def\":{\"all\":[1],\"hints\":{\"regular\":7},\"levelParams\":[],\"name\":1,\"safety\":\"unsafe\",\"type\":3,\"value\":4}}" true,
  cursorCase "{\"def\":{\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" true,
  cursorCase "{\"def\":{\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,\"safety\":\"partial\",\"type\":3,\"value\":4}}" true,
  cursorCase "{\"thm\":{\"all\":[83],\"levelParams\":[6],\"name\":83,\"type\":377,\"value\":448}}" true,
  cursorCase "{\"thm\":{\"levelParams\":[],\"name\":83,\"type\":377,\"value\":448}}" true,
  cursorCase "{\"opaque\":{\"all\":[1],\"isUnsafe\":true,\"levelParams\":[],\"name\":1,\"type\":2,\"value\":3}}" true,
  cursorCase "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[4],\"name\":1,\"type\":2}}" true,
  cursorCase "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[4,5],\"name\":1,\"type\":2}}" true,
  cursorCase ("{\"inductive\":{\"ctors\":[" ++ ctorJ ++ "],\"recs\":[" ++ recJ ++ "],\"types\":[" ++ typeJ ++ "]}}") true,
  cursorCase ("{\"inductive\":{\"all\":[1],\"ctors\":[],\"isUnsafe\":false,\"recs\":[],\"types\":[" ++ typeJ ++ "]}}") true,
  cursorCase "{\"inductive\":{\"ctors\":[{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1}],\"recs\":[],\"types\":[]}}" true,
  cursorCase "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[],\"hasEta\":false,\"hasLargeElim\":true,\"hasProjections\":false,\"isImpredicative\":false,\"isK\":true,\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}" true,
  -- white space between the tokens, and around the line
  cursorCase " { \"ie\" : 2 , \"lam\" : { \"binderInfo\" : \"implicit\" , \"body\" : 1 , \"name\" : 4 , \"type\" : 1 } } " true,
  cursorCase "\t{\"il\":2,\"max\":[ 1 , 0 ]}\r" true,
  cursorCase "{\"const\":{\"name\":1,\"us\":[ ]},\"ie\":1}" true,
  -- escapes in values are read; in names and in binderInfo the cursor gives up
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"x\\ty\\u00e9\\ud83d\\ude00\"}}" true,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"caf\u00e9 \u2200\"}}" true,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"\\ud800\"}}" false,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"\\udc00x\"}}" false,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"\\x\"}}" false,
  cursorCase "{\"il\":2,\"par\\u0061m\":4}" false,
  cursorCase "{\"\\u0069l\":2,\"param\":4}" false,
  cursorCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"\\u0069mplicit\",\"body\":3,\"name\":2,\"type\":1}}" false,
  cursorCase "{\"ie\":9,\"natVal\":\"\\u0031\"}" false,
  -- numbers: big ones are read; a sign, a fraction or an exponent makes the cursor give up
  cursorCase "{\"il\":2,\"param\":18446744073709551617}" true,
  cursorCase "{\"il\":2,\"param\":1234567890123456789}" true,
  cursorCase "{\"ie\":1234567890123456789012345,\"bvar\":0}" true,
  cursorCase "{\"il\":2,\"param\":0}" true,
  cursorCase "{\"ie\":6,\"sort\":-0}" false,
  cursorCase "{\"ie\":6,\"sort\":-1}" false,
  cursorCase "{\"ie\":6,\"sort\":01}" false,
  cursorCase "{\"ie\":6,\"sort\":1.0}" false,
  cursorCase "{\"ie\":6,\"sort\":1e0}" false,
  cursorCase "{\"ie\":6,\"sort\":1E0}" false,
  cursorCase "{\"ie\":6,\"sort\":1.}" false,
  cursorCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,-0,2]}}" false,
  cursorCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,2.0]}}" false,
  cursorCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,2,]}}" false,
  cursorCase "{\"ie\":5,\"const\":{\"name\":7,\"us\":[,1]}}" false,
  -- repeated names, other orders, unknown members
  cursorCase "{\"app\":{\"arg\":1,\"arg\":2,\"fn\":3},\"ie\":1}" false,
  cursorCase "{\"app\":{\"arg\":1,\"fn\":3,\"fn\":3},\"ie\":1}" false,
  cursorCase "{\"app\":{\"arg\":1,\"fn\":3},\"ie\":1,\"ie\":1}" false,
  cursorCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"nondep\":true,\"type\":3,\"value\":4}}" false,
  cursorCase "{\"def\":{\"hints\":{\"regular\":1,\"regular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" false,
  cursorCase "{\"app\":{\"fn\":1,\"arg\":2},\"ie\":3}" false,
  cursorCase "{\"thm\":{\"name\":83,\"levelParams\":[6],\"type\":377,\"value\":448}}" false,
  cursorCase "{\"il\":2,\"param\":4,\"extra\":null}" false,
  cursorCase "{\"app\":{\"arg\":1,\"fn\":3},\"in\":1}" false,
  cursorCase "{\"ie\":1,\"in\":1}" false,
  cursorCase "{\"ie\":1}" false,
  cursorCase "{}" false,
  cursorCase "{\"meta\":{\"exporter\":{\"name\":\"lean4export\"}}}" false,
  cursorCase "{\"mdata\":{\"expr\":1},\"ie\":2}" false,
  cursorCase "{\"ie\":8,\"byteArrayVal\":\"00af10\"}" false,
  -- values of the wrong kind
  cursorCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":0,\"type\":3,\"value\":4}}" false,
  cursorCase "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":tru,\"type\":3,\"value\":4}}" false,
  cursorCase "{\"ie\":9,\"natVal\":\"\"}" false,
  cursorCase "{\"ie\":9,\"natVal\":\"12a\"}" false,
  cursorCase "{\"ie\":9,\"natVal\":12}" false,
  cursorCase "{\"il\":2,\"max\":[1]}" false,
  cursorCase "{\"il\":2,\"max\":[1,2,3]}" false,
  cursorCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"Default\",\"body\":3,\"name\":2,\"type\":1}}" false,
  cursorCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"defaultx\",\"body\":3,\"name\":2,\"type\":1}}" false,
  cursorCase "{\"ie\":4,\"lam\":{\"binderInfo\":\"\",\"body\":3,\"name\":2,\"type\":1}}" false,
  cursorCase "{\"ie\":4,\"lam\":{\"binderInfo\":1,\"body\":3,\"name\":2,\"type\":1}}" false,
  cursorCase "{\"def\":{\"hints\":\"regular\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":4}}" false,
  cursorCase "{\"axiom\":{\"isUnsafe\":0,\"levelParams\":[],\"name\":1,\"type\":2}}" false,
  cursorCase "{\"thm\":{\"levelParams\":[],\"name\":83,\"type\":377,\"value\":448},\"ie\":1}" false,
  -- truncated lines, and text after the line
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7" false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":" false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie" false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5}," false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5" false,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"x" false,
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"x\\" false,
  cursorCase "{" false,
  cursorCase "" false,
  cursorCase "   " false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}}" false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7} x" false,
  cursorCase "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}{}" false,
  -- control characters and invalid UTF-8 inside a string
  cursorCase "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a\tb\"}}" false,
  cursorCaseB ("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a".toUTF8 ++ ⟨#[0xFF]⟩ ++ "\"}}".toUTF8) false,
  cursorCaseB ("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a".toUTF8 ++ ⟨#[0xC3]⟩ ++ "\"}}".toUTF8) false,
  cursorCaseB ("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a".toUTF8 ++ ⟨#[0xED, 0xA0, 0x80]⟩ ++ "\"}}".toUTF8) false,
  cursorCaseB ("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a".toUTF8 ++ ⟨#[0xC0, 0xAF]⟩ ++ "\"}}".toUTF8) false,
  cursorCaseB ("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a".toUTF8 ++ ⟨#[0xF0, 0x9F, 0x98, 0x80]⟩ ++ "\"}}".toUTF8) true,
  cursorCaseB ("{\"ie\":4,\"lam\":{\"binderInfo\":\"".toUTF8 ++ ⟨#[0xFF]⟩ ++ "\",\"body\":3,\"name\":2,\"type\":1}}".toUTF8) false,
  cursorCaseB ("{\"".toUTF8 ++ ⟨#[0xFF]⟩ ++ "\":2,\"param\":4}".toUTF8) false,
  cursorCaseB (⟨#[0xEF, 0xBB, 0xBF]⟩ ++ "{\"il\":2,\"param\":4}".toUTF8) false
]

/-- The line `{"il":2,"param":4}` read where it stops before its end, or runs past a newline:
the cursor gives up. -/
private def cursorSliceCases : Array Bool :=
  let b := "{\"il\":2,\"param\":4}\n{\"il\":3,\"param\":4}".toUTF8
  let c := "{\"il\":2,\n\"param\":4}".toUTF8
  #[decodeLineCursorAt true b 0 18 == some (.level 2 (.param 4)),
    decodeLineCursorAt true b 19 b.size == some (.level 3 (.param 4)),
    decodeLineCursorAt true b 0 17 == none,
    decodeLineCursorAt true b 0 10 == none,
    decodeLineCursorAt true c 0 8 == none,
    decodeLineCursorAt false b 0 18 == none]

private def checkCases : IO Unit := do
  for i in [:directCases.size] do
    unless directCases[i]! do
      throw <| IO.userError s!"JsonLib direct decoder guard {i + 1} failed"
  for i in [:fastCases.size] do
    unless fastCases[i]! do
      throw <| IO.userError s!"JsonLib first-reader guard {i + 1} failed"
  for i in [:cursorCases.size] do
    unless cursorCases[i]! do
      throw <| IO.userError s!"JsonLib cursor guard {i + 1} failed"
  for i in [:cursorSliceCases.size] do
    unless cursorSliceCases[i]! do
      throw <| IO.userError s!"JsonLib cursor slice guard {i + 1} failed"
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
