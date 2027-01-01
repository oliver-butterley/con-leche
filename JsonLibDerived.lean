module

public import JsonLibSmoke
public import JsonLib.Deriving

public section

open ConLeche.Frontend
open JsonLib

/-! # The line records, read by `deriving FromJson`

A trial (`trial/derived-reader`): how much of the hand-written cursor reader of `JsonLibSmoke.Cursor` can plain
types with `deriving FromJson` replace? The wire types below mirror lean4export's records, one structure per
object shape, with their fields in the order in which lean4export writes the members (sorted by name): the
derived reader from the text expects members in the order of the fields, and gives up on any other order.

A line is an object with one index member (`ie`, `il` or `in`) and one payload member, whose name is the kind,
or, for a declaration, with one member only. No derived form expresses "an index next to a tagged payload"
(a derived inductive type wants an object with exactly one member), so the line is one flat structure with
every member optional (`Line`), and `Line.toRec` checks that exactly one index and one payload of the same
table are present. Every type is `json_strict`, so that an unknown member makes the derived reader give up, as
the hand-written one does.

Where the derived reader gives up, or `toRec` refuses, the line goes to `decodeLineWithJsonLib`, as with the
hand-written cursor, so the record is the same whichever reads it. -/

-- con-leche's own types, derived as they are: their JSON forms are those of lean4export.
deriving instance JsonLib.FromJson for BinderInfoRec

namespace JsonLibDerived

/-- `HintsRec` with an argument without a name: derived for `HintsRec` itself, `regular (n : Nat)` would be
`{"regular":{"n":1}}`, since an argument with a name is a member; lean4export writes `{"regular":1}`. -/
inductive Hints where
  | «abbrev»
  | «opaque»
  | regular : Nat → Hints
  deriving JsonLib.FromJson

def Hints.toRec : Hints → HintsRec
  | .abbrev => .abbrev
  | .opaque => .opaque
  | .regular n => .regular n

structure App where
  arg : Nat
  fn : Nat

structure Binder where
  binderInfo : BinderInfoRec
  body : Nat
  name : Nat
  type : Nat

structure Const where
  name : Nat
  us : List Nat

structure LetE where
  body : Nat
  name : Nat
  nondep : Bool := false
  type : Nat
  value : Nat

structure Proj where
  idx : Nat
  struct : Nat
  typeName : Nat

structure StrName where
  pre : Nat
  str : String

structure NumName where
  i : Nat
  pre : Nat

structure Defn where
  all : Option (List Nat) := none
  hints : Hints := .regular 0
  levelParams : List Nat
  name : Nat
  safety : String
  type : Nat
  value : Nat

structure Thm where
  all : Option (List Nat) := none
  levelParams : List Nat
  name : Nat
  type : Nat
  value : Nat

structure Opaq where
  all : Option (List Nat) := none
  isUnsafe : Bool
  levelParams : List Nat
  name : Nat
  type : Nat
  value : Nat

structure Axiom where
  isUnsafe : Bool
  levelParams : List Nat
  name : Nat
  type : Nat

structure Quot where
  kind : String
  levelParams : List Nat
  name : Nat
  type : Nat

structure Rule where
  ctor : Nat
  nfields : Nat
  rhs : Nat

structure IndCtor where
  cidx : Option Nat := none
  induct : Option Nat := none
  isUnsafe : Bool
  levelParams : List Nat
  name : Nat
  numFields : Nat
  numParams : Nat
  type : Nat

structure IndRec where
  all : List Nat
  isUnsafe : Bool
  k : Bool
  levelParams : List Nat
  name : Nat
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List Rule
  type : Nat

structure IndType where
  all : List Nat
  ctors : List Nat
  hasEta : Option Bool := none
  hasLargeElim : Option Bool := none
  hasProjections : Option Bool := none
  isImpredicative : Option Bool := none
  isK : Option Bool := none
  isRec : Bool
  isReflexive : Option Bool := none
  isUnsafe : Bool
  levelParams : List Nat
  name : Nat
  numIndices : Nat
  numNested : Nat
  numParams : Nat
  type : Nat

structure Induct where
  all : Option (List Nat) := none
  ctors : List IndCtor
  isUnsafe : Option Bool := none
  recs : List IndRec
  types : List IndType

/-- Every kind of line, as one object with every member optional, in lean4export's (sorted) order. -/
structure Line where
  app : Option App := none
  «axiom» : Option Axiom := none
  bvar : Option Nat := none
  const : Option Const := none
  «def» : Option Defn := none
  forallE : Option Binder := none
  ie : Option Nat := none
  il : Option Nat := none
  imax : Option (Nat × Nat) := none
  «in» : Option Nat := none
  «inductive» : Option Induct := none
  lam : Option Binder := none
  letE : Option LetE := none
  max : Option (Nat × Nat) := none
  natVal : Option String := none
  num : Option NumName := none
  «opaque» : Option Opaq := none
  param : Option Nat := none
  proj : Option Proj := none
  quot : Option Quot := none
  sort : Option Nat := none
  str : Option StrName := none
  strVal : Option String := none
  succ : Option Nat := none
  thm : Option Thm := none

attribute [json_strict] App Binder Const LetE Proj StrName NumName Defn Thm Opaq Axiom Quot Rule IndCtor IndRec
  IndType Induct Line

deriving instance JsonLib.FromJson for App, Binder, Const, LetE, Proj, StrName, NumName, Defn, Thm, Opaq, Axiom,
  Quot, Rule, IndCtor, IndRec, IndType, Induct, Line

/-! ## To con-leche's records -/

@[inline] def cv (name : Nat) (ls : List Nat) (type : Nat) : CVRec := ⟨name, ls, type⟩

/-- A `natVal` literal: a string of decimal digits, as `Fast.natVal?` reads it (no sign, no other byte). -/
def natLit? (s : String) : Option Nat :=
  let b := s.toUTF8
  if 0 < b.size then JsonLibSmoke.Direct.digitsFrom b 0 b.size 0 else none

@[inline] def cnt {α : Type} (x : Option α) : Nat := if x.isSome then 1 else 0

/-- The record of a line, if it has exactly one payload, and the index of the same table (none for a declaration). -/
def Line.toRec (l : Line) : Option LineRec :=
  let e := cnt l.app + cnt l.bvar + cnt l.const + cnt l.forallE + cnt l.lam + cnt l.letE + cnt l.natVal + cnt l.proj +
    cnt l.sort + cnt l.strVal
  let v := cnt l.imax + cnt l.max + cnt l.param + cnt l.succ
  let n := cnt l.num + cnt l.str
  let d := cnt l.«axiom» + cnt l.«def» + cnt l.«inductive» + cnt l.«opaque» + cnt l.quot + cnt l.thm
  if e + v + n + d != 1 then none else
  match l.ie, l.il, l.«in» with
  | some i, none, none =>
    if e != 1 then none else .expr i <$>
    match l.app, l.forallE, l.lam, l.const with
    | some a, _, _, _ => some (.app a.fn a.arg)
    | _, some b, _, _ => some (.forallE b.name b.binderInfo b.type b.body)
    | _, _, some b, _ => some (.lam b.name b.binderInfo b.type b.body)
    | _, _, _, some c => some (.const c.name c.us)
    | none, none, none, none =>
      match l.bvar, l.sort, l.letE, l.proj, l.natVal, l.strVal with
      | some k, _, _, _, _, _ => some (.bvar k)
      | _, some u, _, _, _, _ => some (.sort u)
      | _, _, some x, _, _, _ => some (.letE x.name x.type x.value x.body x.nondep)
      | _, _, _, some p, _, _ => some (.proj p.typeName p.idx p.struct)
      | _, _, _, _, some s, _ => (natLit? s).map .natVal
      | _, _, _, _, _, some s => some (.strVal s)
      | _, _, _, _, _, _ => none
  | none, some i, none =>
    if v != 1 then none else .level i <$>
    match l.succ, l.max, l.imax, l.param with
    | some u, _, _, _ => some (.succ u)
    | _, some (a, b), _, _ => some (.max a b)
    | _, _, some (a, b), _ => some (.imax a b)
    | _, _, _, some p => some (.param p)
    | _, _, _, _ => none
  | none, none, some i =>
    if n != 1 then none else .name i <$>
    match l.str, l.num with
    | some s, _ => some (.str s.pre s.str)
    | _, some x => some (.num x.pre x.i)
    | _, _ => none
  | none, none, none =>
    if d != 1 then none else .decl <$>
    match l.«def», l.thm, l.«inductive» with
    | some x, _, _ => some (.defn (cv x.name x.levelParams x.type) x.value x.hints.toRec x.safety)
    | _, some x, _ => some (.thm (cv x.name x.levelParams x.type) x.value)
    | _, _, some x => some (.ind (x.types.map IndType.toRec) (x.ctors.map IndCtor.toRec) (x.recs.map IndRec.toRec))
    | none, none, none =>
      match l.«opaque», l.«axiom», l.quot with
      | some x, _, _ => some (.opaq (cv x.name x.levelParams x.type) x.value x.isUnsafe)
      | _, some x, _ => some (.ax (cv x.name x.levelParams x.type) x.isUnsafe)
      | _, _, some x => some (.quot (cv x.name x.levelParams x.type) x.kind)
      | _, _, _ => none
  | _, _, _ => none
where
  IndType.toRec (t : IndType) : IndTypeRec :=
    { cv := cv t.name t.levelParams t.type, ctors := t.ctors, isRec := t.isRec, isUnsafe := t.isUnsafe,
      numIndices := t.numIndices, numNested := t.numNested, numParams := t.numParams, all := t.all,
      isImpredicative := t.isImpredicative, isK := t.isK, hasProjections := t.hasProjections, hasEta := t.hasEta,
      hasLargeElim := t.hasLargeElim }
  IndCtor.toRec (c : IndCtor) : IndCtorRec :=
    { cv := cv c.name c.levelParams c.type, isUnsafe := c.isUnsafe, numFields := c.numFields,
      numParams := c.numParams, cidx := c.cidx, induct := c.induct }
  IndRec.toRec (r : IndRec) : IndRecRec :=
    { cv := cv r.name r.levelParams r.type, isUnsafe := r.isUnsafe, k := r.k, numIndices := r.numIndices,
      numMinors := r.numMinors, numMotives := r.numMotives, numParams := r.numParams,
      rules := r.rules.map fun x => ⟨x.ctor, x.nfields, x.rhs⟩, all := r.all }

/-! ## The readers -/

/-- The derived reader from the text of `Line`, as `fromBytes?` runs it first. -/
@[inline] def lineText : JsonLib.Internal.TextReader Line := (JsonLib.FromJson.fromText (α := Line)).text

/-- The derived reader on the line of `b` from `start` to `stop`, in place, by the cursor's `lineUnchecked`
(internal API: there is no public way to run a derived reader on part of a buffer). `fits` as for
`JsonLibSmoke.decodeLineCursorAt`. -/
@[inline] def decodeAt (fits : Bool) (b : @& ByteArray) (start stop : Nat) : Option LineRec :=
  if fits then
    match JsonLib.Internal.Cursor.lineUnchecked lineText JsonLibSmoke.Cursor.options b start.toUSize stop.toUSize with
    | some l => l.toRec
    | none => none
  else none

/-- The line alone, by the public API: `fromBytes?` (the derived reader from the text first, then the index). -/
def decodeCopy (line : ByteArray) : Option LineRec :=
  match JsonLib.fromBytes? Line line JsonLibSmoke.readOptions with
  | .ok l => l.toRec
  | .error _ => none

/-- The derived reader on a whole line, in place. -/
def decodeWhole (line : ByteArray) : Option LineRec :=
  decodeAt (JsonLib.Internal.Cursor.fits JsonLibSmoke.Cursor.options line) line 0 line.size


/-! ## Hybrid: the hand-written line dispatch, the derived payload readers

An experiment to split the gap: the line (index and payload name) is read as `JsonLibSmoke.Cursor.line` reads it, and
each payload by the derived reader of its structure. Not a proposal. -/

namespace Hybrid

open JsonLib.Internal (TextReader TextResult stringFromText)
open JsonLib.Internal.Cursor
open JsonLibSmoke.Cursor (nat natPair natVal andThen kindOf natF)

@[inline] def txt (α : Type) [JsonLib.FromJson α] : TextReader α := (JsonLib.FromJson.fromText (α := α)).text

def exprPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult ExprRec :=
  let v := n.value
  let c := n.head a
  if c == 97 then (if n.is a "app" then (txt App |>.map fun x => ExprRec.app x.fn x.arg) o a v else .fail)
  else if c == 108 then
    if n.is a "lam" then (txt Binder |>.map fun b => ExprRec.lam b.name b.binderInfo b.type b.body) o a v
    else if n.is a "letE" then (txt LetE |>.map fun x => ExprRec.letE x.name x.type x.value x.body x.nondep) o a v
    else .fail
  else if c == 102 then
    (if n.is a "forallE" then (txt Binder |>.map fun b => ExprRec.forallE b.name b.binderInfo b.type b.body) o a v
     else .fail)
  else if c == 99 then (if n.is a "const" then (txt Const |>.map fun x => ExprRec.const x.name x.us) o a v else .fail)
  else if c == 98 then (if n.is a "bvar" then (nat.map .bvar) o a v else .fail)
  else if c == 115 then
    if n.is a "sort" then (nat.map .sort) o a v
    else if n.is a "strVal" then (stringFromText.map .strVal) o a v
    else .fail
  else if c == 112 then (if n.is a "proj" then (txt Proj |>.map fun x => ExprRec.proj x.typeName x.idx x.struct) o a v
    else .fail)
  else if c == 110 then (if n.is a "natVal" then (natVal.map .natVal) o a v else .fail)
  else .fail

def levelPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult LevelRec :=
  JsonLibSmoke.Cursor.levelPayload o a n

def namePayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult NameRec :=
  let v := n.value
  if n.is a "str" then (txt StrName |>.map fun x => NameRec.str x.pre x.str) o a v
  else if n.is a "num" then (txt NumName |>.map fun x => NameRec.num x.pre x.i) o a v
  else .fail

def declPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult DeclRec :=
  let v := n.value
  let one (l : Line) : Option DeclRec := match l.toRec with | some (.decl d) => some d | _ => none
  if n.is a "def" then (txt Defn |>.map fun x => DeclRec.defn (cv x.name x.levelParams x.type) x.value x.hints.toRec x.safety) o a v
  else if n.is a "thm" then (txt Thm |>.map fun x => DeclRec.thm (cv x.name x.levelParams x.type) x.value) o a v
  else if n.is a "inductive" then
    match (txt Induct) o a v with
    | .ok x e => match one { «inductive» := some x } with | some d => .ok d e | none => .fail
    | .fail => .fail
  else if n.is a "opaque" then (txt Opaq |>.map fun x => DeclRec.opaq (cv x.name x.levelParams x.type) x.value x.isUnsafe) o a v
  else if n.is a "axiom" then (txt Axiom |>.map fun x => DeclRec.ax (cv x.name x.levelParams x.type) x.isUnsafe) o a v
  else if n.is a "quot" then (txt Quot |>.map fun x => DeclRec.quot (cv x.name x.levelParams x.type) x.kind) o a v
  else .fail

/-- `JsonLibSmoke.Cursor.line` with the payloads above. -/
def line : TextReader LineRec := fun o a i =>
  obj a i fun p =>
  let n := keyAt a p true
  if n.value = 0 then .fail else
  if n.length == 2 && n.head a == 105 then
    let c := a.get! (n.start + 1).toNat
    match nat o a n.value with
    | .fail => .fail
    | .ok ix e =>
      let m := keyAt a e false
      if m.value = 0 then .fail
      else if c == 101 then andThen (exprPayload o a m) fun x e => close a e (.expr ix x)
      else if c == 108 then andThen (levelPayload o a m) fun x e => close a e (.level ix x)
      else if c == 110 then andThen (namePayload o a m) fun x e => close a e (.name ix x)
      else .fail
  else
    let k := kindOf a n
    if k == 0 then andThen (exprPayload o a n) fun x e => natF o a e false "ie" fun ix e => close a e (.expr ix x)
    else if k == 1 then andThen (levelPayload o a n) fun x e => natF o a e false "il" fun ix e => close a e (.level ix x)
    else if k == 2 then andThen (namePayload o a n) fun x e => natF o a e false "in" fun ix e => close a e (.name ix x)
    else if k == 3 then andThen (declPayload o a n) fun x e => close a e (.decl x)
    else .fail

@[inline] def decodeAt (fits : Bool) (b : @& ByteArray) (start stop : Nat) : Option LineRec :=
  if fits then JsonLib.Internal.Cursor.lineUnchecked line JsonLibSmoke.Cursor.options b start.toUSize stop.toUSize
  else none

end Hybrid

/-! ## Parity -/

/-- Every line of the file: where a derived path answers, it gives the record of the proved scanner, and the
in-place reader answers the same inside the whole file as on the line alone. The result: lines, lines left by the
hand-written cursor, by the derived reader in place, by `fromBytes?`. -/
def checkFile (path : System.FilePath) : IO (Nat × Nat × Nat × Nat) := do
  let bytes ← IO.FS.readBinFile path
  let fits := JsonLib.Internal.Cursor.fits JsonLibSmoke.Cursor.options bytes
  let mut checked := 0
  let mut hand := 0
  let mut inPlace := 0
  let mut copy := 0
  let mut pos := 0
  for line in JsonLibSmoke.lines bytes do
    let ref := JsonLibSmoke.decodeLineWithConLeche line
    let h := JsonLibSmoke.decodeLineCursor line
    let w := decodeWhole line
    let f := decodeAt fits bytes pos (pos + line.size)
    let c := decodeCopy line
    let y := Hybrid.decodeAt fits bytes pos (pos + line.size)
    if y.isSome && y != ref then throw <| IO.userError s!"hybrid mismatch at line {checked + 1}"
    if y.isNone != h.isNone then throw <| IO.userError s!"hybrid coverage differs at line {checked + 1}"
    if ref.isNone then throw <| IO.userError s!"scanner rejected line {checked + 1} of {path}"
    if h.isSome && h != ref then throw <| IO.userError s!"hand-written mismatch at line {checked + 1}"
    if w.isSome && w != ref then throw <| IO.userError s!"derived mismatch at line {checked + 1}"
    if f != w then throw <| IO.userError s!"derived in-file mismatch at line {checked + 1}"
    if c.isSome && c != ref then throw <| IO.userError s!"fromBytes? mismatch at line {checked + 1}"
    if h.isNone then hand := hand + 1
    if w.isNone then
      inPlace := inPlace + 1
      if inPlace ≤ 6 then
        let txt := (String.fromUTF8? line).getD "?"
        IO.println s!"  left by derived: {(txt.take 160).copy}"
    if c.isNone then copy := copy + 1
    checked := checked + 1
    pos := pos + line.size + 1
  return (checked, hand, inPlace, copy)

/-- Lines of the smoke cases and more edge cases: each derived path answers either `none` or the scanner's record. -/
def edgeLines : List String := [
  "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1}}",
  "{\"lam\":{\"type\":1,\"name\":2,\"body\":3,\"binderInfo\":\"instImplicit\"},\"ie\":4}",
  "{\"ie\":4,\"lam\":{\"binderInfo\":\"\\u0069mplicit\",\"body\":3,\"name\":2,\"type\":1}}",
  "{\"ie\":4,\"lam\":{\"binderInfo\":\"Default\",\"body\":3,\"name\":2,\"type\":1}}",
  "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2}}",
  "{\"ie\":4,\"lam\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":1,\"type\":1}}",
  "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,-0,2]}}",
  "{\"ie\":5,\"const\":{\"us\":[],\"name\":7}}",
  "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,2.0]}}",
  "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,2e0]}}",
  "{\"ie\":5,\"const\":{\"name\":7,\"us\":[1,1e2]}}",
  "{\"ie\":5,\"const\":{\"name\":7,\"us\":{}}}",
  "{\"ie\":6,\"bvar\":0}",
  "{\"ie\":6,\"sort\":-0}",
  "{\"ie\":6,\"sort\":-1}",
  "{\"ie\":6,\"sort\":1e1}",
  "{\"ie\":6,\"sort\":1,\"bvar\":1}",
  "{\"in\":6,\"bvar\":1}",
  "{\"ie\":6,\"in\":6,\"bvar\":1}",
  "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"type\":3,\"value\":4}}",
  "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":true,\"type\":3,\"value\":4}}",
  "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":1,\"type\":3,\"value\":4}}",
  "{\"ie\":7,\"letE\":{\"body\":1,\"name\":2,\"nondep\":null,\"type\":3,\"value\":4}}",
  "{\"ie\":8,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":9}}",
  "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"a\\nb\"}}",
  "{\"in\":3,\"num\":{\"i\":4,\"pre\":1}}",
  "{\"in\":3,\"num\":{\"i\":4,\"pre\":1,\"str\":\"x\"}}",
  "{\"il\":2,\"succ\":1}",
  "{\"il\":2,\"max\":[1,0]}",
  "{\"il\":2,\"imax\":[1,0,3]}",
  "{\"il\":2,\"param\":4}",
  "{\"il\":2,\"param\":18446744073709551617}",
  "{\"il\":2,\"param\":4,\"extra\":null}",
  "{\"il\":2,\"par\\u0061m\":4}",
  "{\"il\":2}",
  "{}",
  "{\"ie\":1,\"natVal\":\"12\"}",
  "{\"ie\":1,\"natVal\":\"-12\"}",
  "{\"ie\":1,\"natVal\":\"1_2\"}",
  "{\"ie\":1,\"natVal\":\"\"}",
  "{\"ie\":1,\"strVal\":\"x\"}",
  "{\"ie\":1,\"strVal\":null}",
  "{\"ie\":null,\"bvar\":1}",
  "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":2,\"value\":3}}",
  "{\"thm\":{\"all\":null,\"levelParams\":[],\"name\":1,\"type\":2,\"value\":3}}",
  "{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":2,\"value\":3},\"ie\":1}",
  "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":2,\"value\":3}}",
  "{\"def\":{\"hints\":{\"regular\":4},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":2,\"value\":3}}",
  "{\"def\":{\"hints\":{\"regular\":4,\"x\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":2,\"value\":3}}",
  "{\"def\":{\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":2,\"value\":3}}",
  "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}",
  "{\"quot\":{\"kind\":\"type\",\"levelParams\":[],\"name\":1,\"type\":2}}",
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}}}"
]

def checkEdges : IO Nat := do
  let mut bad := 0
  for s in edgeLines do
    let b := s.toUTF8
    let ref := JsonLibSmoke.decodeLineWithConLeche b
    let w := decodeWhole b
    let c := decodeCopy b
    let okW := w.isNone || w == ref
    let okC := c.isNone || c == ref
    if !okW || !okC then
      bad := bad + 1
      IO.println s!"edge DIVERGES (inPlace ok={okW}, fromBytes? ok={okC}; scanner accepts={ref.isSome}): {s}"
  return bad

end JsonLibDerived
