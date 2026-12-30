module

public import JsonLib.Doc
public import ConLeche.Verify.Scan.Spec.Schema
public import ConLeche.Frontend.Scan.Scanner

public section

open ConLeche.Frontend

deriving instance DecidableEq for NameRec
deriving instance DecidableEq for LevelRec
deriving instance DecidableEq for BinderInfoRec
deriving instance DecidableEq for ExprRec
deriving instance DecidableEq for CVRec
deriving instance DecidableEq for HintsRec
deriving instance DecidableEq for RuleRec
deriving instance DecidableEq for IndTypeRec
deriving instance DecidableEq for IndCtorRec
deriving instance DecidableEq for IndRecRec
deriving instance DecidableEq for DeclRec
deriving instance DecidableEq for LineRec

namespace JsonLibSmoke

/-! This is an equivalence harness, not a candidate fast parser. It parses
each line into a JsonLib document/index, recursively makes a ConLeche.Json
value tree through `Doc.Node` accessors, then calls the existing schema
decoder. It preserves member order and repeated members. -/

def isDigit (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57

def integerLexeme (b : ByteArray) : Bool :=
  let bytes := b.data.toList
  let digits := if bytes.head? == some 45 then bytes.drop 1 else bytes
  match digits with
  | [] => false
  | [0x30] => true
  | 0x30 :: _ => false
  | first :: rest =>
    49 ≤ first.toNat && first.toNat ≤ 57 && rest.all isDigit

partial def toConLecheJson {d : JsonLib.Doc} (n : d.Node) : Option ConLeche.Json :=
  match n.kind with
  | .null => some .null
  | .bool => n.bool?.toOption.map ConLeche.Json.bool
  | .number =>
    if integerLexeme n.source then n.int?.toOption.map ConLeche.Json.num else none
  | .string => n.str?.toOption.map ConLeche.Json.str
  | .array => (n.elems?.toOption).bind fun xs =>
    xs.toList.mapM toConLecheJson |>.map ConLeche.Json.arr
  | .object => (n.allMembers?.toOption).bind fun members => do
    let pairs ← members.toList.mapM fun (key, value) => do
      return (← key.str?.toOption, ← toConLecheJson value)
    return .obj pairs

@[inline] private def twoFields (value : ConLeche.Json) (first second : String) :
    Option (ConLeche.Json × ConLeche.Json) :=
  match value with
  | .obj [(k₁, v₁), (k₂, v₂)] =>
    if k₁ == first && k₂ == second then some (v₁, v₂)
    else if k₁ == second && k₂ == first then some (v₂, v₁)
    else none
  | _ => none

/-- Recognize exactly the two objects required by the ordinary app schema.
The shared tree conversion has already decoded keys and checked numeric
lexemes. Other shapes are handled by the ordinary schema decoder. -/
@[inline] private def decodeAppLine (value : ConLeche.Json) : Option LineRec := do
  let (payload, index) ← twoFields value "app" "ie"
  let (arg, fn) ← twoFields payload "arg" "fn"
  return .expr (← index.nat?) (.app (← fn.nat?) (← arg.nat?))

def decodeConLecheJson (value : ConLeche.Json) : Option LineRec :=
  decodeAppLine value <|> decodeLine value

def decodeJsonLibTree (line : ByteArray) : Option ConLeche.Json := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  toConLecheJson doc.root

/-- The reference path: the JsonLib document made into a `ConLeche.Json`
tree, then read by the schema decoder. -/
def decodeLineViaTree (line : ByteArray) : Option LineRec :=
  (decodeJsonLibTree line).bind decodeConLecheJson

/-! ## Direct decoding from the document

The table lines (names, levels, expressions other than literals) are read
straight from the JsonLib document's nodes, with no `ConLeche.Json` tree and
no trial of the schema's line kinds one after another. The direct reader is
conservative: it answers only for a line whose objects have exactly the keys
of one kind, each once, and whose numbers are plain digit strings. For such a
line it gives the record the schema decoder gives. For every other line it
answers `none`, and the line goes through the tree and the schema decoder,
which accept or reject it. -/

namespace Direct

variable {d : JsonLib.Doc}

/-- The value of the decimal digits from `i` to `e`, if all are digits. -/
def digitsFrom (b : @& ByteArray) (i e acc : Nat) : Option Nat :=
  if i < e then
    let c := b.get! i
    if 48 ≤ c && c ≤ 57 then digitsFrom b (i + 1) e (10 * acc + (c - 48).toNat) else none
  else some acc
termination_by e - i

/-- A number written as a plain natural number: digits, no sign, and no
leading zero unless it is `0`. -/
@[inline] def nat? (n : d.Node) : Option Nat :=
  match n.kind with
  | .number =>
    let s := n.start
    let e := n.endOf
    if s < e then
      if d.bytes.get! s == 48 then (if e == s + 1 then some 0 else none)
      else digitsFrom d.bytes s e 0
    else none
  | _ => none

@[inline] def bool? (n : d.Node) : Option Bool :=
  match n.kind with
  | .bool => n.bool?.toOption
  | _ => none

@[inline] def str? (n : d.Node) : Option String :=
  match n.kind with
  | .string => n.str?.toOption
  | _ => none

/-- The index of the first key that the name node `k` is. -/
def keyIndex (k : d.Node) (keys : @& Array String) (i : Nat) : Option Nat :=
  if h : i < keys.size then
    if k.isString keys[i] then some i else keyIndex k keys (i + 1)
  else none
termination_by keys.size - i

/-- The members of the object `n`, placed by key: every key is one of
`keys` and none occurs twice. Which keys must occur is the caller's check. -/
def fields (n : d.Node) (keys : @& Array String) : Option (Array (Option d.Node)) :=
  match n.kind with
  | .object =>
    let r := n.foldMembers (fun acc k v => .ok <| acc.bind fun a =>
        match keyIndex k keys 0 with
        | some i => if a[i]!.isSome then none else some (a.set! i (some v))
        | none => none)
      (some (Array.replicate keys.size none))
    match r with
    | .ok r => r
    | .error _ => none
  | _ => none

/-- The array `n` of plain natural numbers. -/
def natList? (n : d.Node) : Option (List Nat) :=
  match n.kind with
  | .array =>
    match n.foldElems (fun acc m => .ok <| acc.bind fun xs => (nat? m).map (· :: xs)) (some []) with
    | .ok r => r.map List.reverse
    | .error _ => none
  | _ => none

@[inline] def natPair? (n : d.Node) : Option (Nat × Nat) :=
  match natList? n with
  | some [a, b] => some (a, b)
  | _ => none

@[inline] def binderInfo? (n : d.Node) : Option BinderInfoRec :=
  match n.kind with
  | .string =>
    if n.isString "default" then some .default
    else if n.isString "implicit" then some .implicit
    else if n.isString "instImplicit" then some .instImplicit
    else if n.isString "strictImplicit" then some .strictImplicit
    else none
  | _ => none

/-- The value at `i`, which must be present. -/
@[inline] def req (a : Array (Option d.Node)) (i : Nat) : Option d.Node := a[i]!

def appKeys : Array String := #["arg", "fn"]
def binderKeys : Array String := #["binderInfo", "body", "name", "type"]
def constKeys : Array String := #["name", "us"]
def letKeys : Array String := #["body", "name", "nondep", "type", "value"]
def projKeys : Array String := #["idx", "struct", "typeName"]
def strNameKeys : Array String := #["pre", "str"]
def numNameKeys : Array String := #["i", "pre"]

def binder? (n : d.Node) : Option (Nat × BinderInfoRec × Nat × Nat) := do
  let a ← fields n binderKeys
  return (← nat? (← req a 2), ← binderInfo? (← req a 0), ← nat? (← req a 3), ← nat? (← req a 1))

/-- The keys of a line: the three index keys, then the payload keys. -/
def lineKeys : Array String :=
  #["ie", "in", "il",
    "app", "forallE", "lam", "const", "bvar", "sort", "letE", "proj",
    "str", "num", "succ", "max", "imax", "param"]

def expr? (k : Nat) (v : d.Node) : Option ExprRec :=
  match k with
  | 3 => do
    let a ← fields v appKeys
    return .app (← nat? (← req a 1)) (← nat? (← req a 0))
  | 4 => do let (n, bi, t, b) ← binder? v; return .forallE n bi t b
  | 5 => do let (n, bi, t, b) ← binder? v; return .lam n bi t b
  | 6 => do
    let a ← fields v constKeys
    return .const (← nat? (← req a 0)) (← natList? (← req a 1))
  | 7 => return .bvar (← nat? v)
  | 8 => return .sort (← nat? v)
  | 9 => do
    let a ← fields v letKeys
    let nondep ← match a[2]! with
      | some x => bool? x
      | none => some false
    return .letE (← nat? (← req a 1)) (← nat? (← req a 3)) (← nat? (← req a 4))
      (← nat? (← req a 0)) nondep
  | 10 => do
    let a ← fields v projKeys
    return .proj (← nat? (← req a 2)) (← nat? (← req a 0)) (← nat? (← req a 1))
  | _ => none

def name? (k : Nat) (v : d.Node) : Option NameRec :=
  match k with
  | 11 => do
    let a ← fields v strNameKeys
    return .str (← nat? (← req a 0)) (← str? (← req a 1))
  | 12 => do
    let a ← fields v numNameKeys
    return .num (← nat? (← req a 1)) (← nat? (← req a 0))
  | _ => none

def level? (k : Nat) (v : d.Node) : Option LevelRec :=
  match k with
  | 13 => return .succ (← nat? v)
  | 14 => do let (a, b) ← natPair? v; return .max a b
  | 15 => do let (a, b) ← natPair? v; return .imax a b
  | 16 => return .param (← nat? v)
  | _ => none

/-- The payload key present in `a`, with its value, if exactly one is. -/
def payload (a : Array (Option d.Node)) (i : Nat) (found : Option (Nat × d.Node)) :
    Option (Nat × d.Node) :=
  if h : i < a.size then
    match a[i] with
    | some v => if found.isSome then none else payload a (i + 1) (some (i, v))
    | none => payload a (i + 1) found
  else found
termination_by a.size - i

/-- A table line read straight from the document, or `none` to defer to
the schema decoder. -/
def line? (n : d.Node) : Option LineRec := do
  let a ← fields n lineKeys
  let (k, v) ← payload a 3 none
  match a[0]!, a[1]!, a[2]! with
  | some i, none, none => return .expr (← nat? i) (← expr? k v)
  | none, some i, none => return .name (← nat? i) (← name? k v)
  | none, none, some i => return .level (← nat? i) (← level? k v)
  | _, _, _ => none

end Direct

/-! ## Reading lines in the order lean4export writes them

The first reader walks the members of each object in turn and expects
exactly the keys of one kind in sorted order, the order lean4export
writes them in: a key that the kind may lack is looked for at its place
in that order and may be missing. There is no table of keys, no search
for a key and no array of members. Any other line, including one whose
keys are in another order, one with a repeated key, an escape in the
payload key of an indexed line, or a number that is not a plain natural
number of at most 18 digits, gets
`none`, and goes to `Direct.line?` and then to the tree path. When it
answers, it gives the record the schema decoder gives: each kind's keys
are distinct, so a walk that meets each expected key at most once, in
increasing order, and ends at the object's end, has seen each key of the
object once and no other key.

Declaration lines (`def`, `thm`, `opaque`, `axiom`, `quot`, `inductive`),
literal lines (`natVal`, `strVal`) are read here too. The `meta` header
is deferred: the tree path reads its whole object, and refuses a fraction
or a lone surrogate inside it, which this reader would not see. -/

namespace Fast

open JsonLib.Internal (kObject kArray kNumber kString kTrue kFalse)

variable {d : JsonLib.Doc}

/-- No plain natural number below 10^18: the value of `word?` for
anything else. -/
@[inline] def noNat : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The digits from `i` to `e`, as a word; `noNat` at a byte that is no
digit. The caller keeps `e - i` at most 18. -/
def digitsW (b : @& ByteArray) (i e : Nat) (acc : UInt64) : UInt64 :=
  if i < e then
    let c := b.get! i
    if 48 ≤ c && c ≤ 57 then digitsW b (i + 1) e (10 * acc + (c - 48).toUInt64) else noNat
  else acc
termination_by e - i

/-- A number written as a plain natural number of at most 18 digits
(no sign, no leading zero unless it is `0`), as a word; `noNat` for any
other value. -/
@[inline] def word? (n : d.Node) : UInt64 :=
  if n.code == kNumber then
    let s := n.start
    let e := n.endOf
    if s < e && e ≤ s + 18 then
      if d.bytes.get! s == 48 then (if e == s + 1 then 0 else noNat)
      else digitsW d.bytes s e 0
    else noNat
  else noNat

@[inline] def nat? (n : d.Node) : Option Nat :=
  let w := word? n
  if w == noNat then none else some w.toNat

@[inline] def bool? (n : d.Node) : Option Bool :=
  let c := n.code
  if c == kTrue then some true else if c == kFalse then some false else none

@[inline] def str? (n : d.Node) : Option String :=
  if n.code == kString then n.str?.toOption else none

/-- The members of an object as a walk: `p` is the slot of the next
member's key, `s` the slot after the object. -/
@[inline] def first (n : d.Node) : Option (Nat × Nat) :=
  if n.code == kObject then some (n.slot + 1, n.stopSlot) else none

/-- The value of the member at `p` if its key is `k`, and the slot of the
member after it. -/
@[inline] def mem (p s : Nat) (k : @& String) : Option (d.Node × Nat) :=
  if p < s && (JsonLib.Internal.node d p).isString k then
    some (JsonLib.Internal.node d (p + 1), JsonLib.Internal.after d.packed (p + 1))
  else none

/-- `mem` for a key the kind may lack: `none` for the value if the
member at `p` has another key. -/
@[inline] def opt (p s : Nat) (k : @& String) : Option d.Node × Nat :=
  if p < s && (JsonLib.Internal.node d p).isString k then
    (some (JsonLib.Internal.node d (p + 1)), JsonLib.Internal.after d.packed (p + 1))
  else (none, p)

/-- The member at `p`, with key `k`, whose value is a plain natural number. -/
@[inline] def natMem (p s : Nat) (k : @& String) : Option (Nat × Nat) := do
  let (v, p) ← mem (d := d) p s k
  return (← nat? v, p)

@[inline] def boolMem (p s : Nat) (k : @& String) : Option (Bool × Nat) := do
  let (v, p) ← mem (d := d) p s k
  return (← bool? v, p)

@[inline] def strMem (p s : Nat) (k : @& String) : Option (String × Nat) := do
  let (v, p) ← mem (d := d) p s k
  return (← str? v, p)

/-- The plain natural numbers of an array from slot `p` to `s`, reversed
onto `acc`. -/
def natsFrom (p s : Nat) (acc : List Nat) : Option (List Nat) :=
  if p < s then
    match nat? (JsonLib.Internal.node d p) with
    | some x =>
      let q := JsonLib.Internal.after d.packed p
      if p < q then natsFrom q s (x :: acc) else none
    | none => none
  else some acc.reverse
termination_by s - p

@[inline] def natList? (n : d.Node) : Option (List Nat) :=
  if n.code == kArray then natsFrom (d := d) (n.slot + 1) n.stopSlot [] else none

@[inline] def natListMem (p s : Nat) (k : @& String) : Option (List Nat × Nat) := do
  let (v, p) ← mem (d := d) p s k
  return (← natList? v, p)

/-- The objects of an array from slot `p` to `s`, each read by `f`,
reversed onto `acc`. -/
@[specialize] def objsFrom {α : Type} (f : d.Node → Option α) (p s : Nat) (acc : List α) :
    Option (List α) :=
  if p < s then
    match f (JsonLib.Internal.node d p) with
    | some x =>
      let q := JsonLib.Internal.after d.packed p
      if p < q then objsFrom f q s (x :: acc) else none
    | none => none
  else some acc.reverse
termination_by s - p

@[inline] def objListMem {α : Type} (f : d.Node → Option α) (p s : Nat) (k : @& String) :
    Option (List α × Nat) := do
  let (v, p) ← mem (d := d) p s k
  if v.code == kArray then return (← objsFrom f (v.slot + 1) v.stopSlot [], p) else none

/-- The walk is at the object's end. -/
@[inline] def done (p s : Nat) : Option Unit := if p == s then some () else none

@[inline] def binderInfo? (n : d.Node) : Option BinderInfoRec :=
  if n.code == kString then
    if n.isString "default" then some .default
    else if n.isString "implicit" then some .implicit
    else if n.isString "instImplicit" then some .instImplicit
    else if n.isString "strictImplicit" then some .strictImplicit
    else none
  else none

/-! ### Payloads -/

def app? (v : d.Node) : Option ExprRec := do
  let (p, s) ← first v
  let (a, p) ← natMem (d := d) p s "arg"
  let (f, p) ← natMem (d := d) p s "fn"
  done p s
  return .app f a

/-- `binderInfo`, `body`, `name`, `type`. -/
@[inline] def binder? (v : d.Node) : Option (Nat × BinderInfoRec × Nat × Nat) := do
  let (p, s) ← first v
  let (bi, p) ← mem (d := d) p s "binderInfo"
  let bi ← binderInfo? bi
  let (b, p) ← natMem (d := d) p s "body"
  let (n, p) ← natMem (d := d) p s "name"
  let (t, p) ← natMem (d := d) p s "type"
  done p s
  return (n, bi, t, b)

def const? (v : d.Node) : Option ExprRec := do
  let (p, s) ← first v
  let (n, p) ← natMem (d := d) p s "name"
  let (us, p) ← natListMem (d := d) p s "us"
  done p s
  return .const n us

def letE? (v : d.Node) : Option ExprRec := do
  let (p, s) ← first v
  let (b, p) ← natMem (d := d) p s "body"
  let (n, p) ← natMem (d := d) p s "name"
  let (nd, p) := opt (d := d) p s "nondep"
  let nd ← match nd with
    | some x => bool? x
    | none => some false
  let (t, p) ← natMem (d := d) p s "type"
  let (x, p) ← natMem (d := d) p s "value"
  done p s
  return .letE n t x b nd

def proj? (v : d.Node) : Option ExprRec := do
  let (p, s) ← first v
  let (i, p) ← natMem (d := d) p s "idx"
  let (st, p) ← natMem (d := d) p s "struct"
  let (t, p) ← natMem (d := d) p s "typeName"
  done p s
  return .proj t i st

def strName? (v : d.Node) : Option NameRec := do
  let (p, s) ← first v
  let (pre, p) ← natMem (d := d) p s "pre"
  let (x, p) ← strMem (d := d) p s "str"
  done p s
  return .str pre x

def numName? (v : d.Node) : Option NameRec := do
  let (p, s) ← first v
  let (i, p) ← natMem (d := d) p s "i"
  let (pre, p) ← natMem (d := d) p s "pre"
  done p s
  return .num pre i

@[inline] def natPair? (v : d.Node) : Option (Nat × Nat) :=
  match natList? v with
  | some [a, b] => some (a, b)
  | _ => none

/-- A `natVal` literal: a string of decimal digits with no escape. -/
def natVal? (v : d.Node) : Option Nat :=
  if v.code == kString then
    let w := v.second
    if w % 2 == 0 then
      let i := v.start + 1
      let e := w / 2 - 1
      if i < e then Direct.digitsFrom d.bytes i e 0 else none
    else none
  else none

/-! ### Declarations -/

/-- `levelParams`, `name`, `type`, from slot `p`. -/
@[inline] def cv (p s : Nat) : Option (CVRec × Nat) := do
  let (ls, p) ← natListMem (d := d) p s "levelParams"
  let (n, p) ← natMem (d := d) p s "name"
  let (t, p) ← natMem (d := d) p s "type"
  return (⟨n, ls, t⟩, p)

/-- The optional `all` of a definition, theorem or opaque: checked and
dropped. -/
@[inline] def allOpt (p s : Nat) : Option Nat := do
  match opt (d := d) p s "all" with
  | (some v, p) => let _ ← natList? v; return p
  | (none, p) => return p

def hints? (v : d.Node) : Option HintsRec :=
  if v.code == kString then
    if v.isString "abbrev" then some .abbrev
    else if v.isString "opaque" then some .opaque
    else none
  else do
    let (p, s) ← first v
    let (n, p) ← natMem (d := d) p s "regular"
    done p s
    return .regular n

def defn? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let p ← allOpt (d := d) p s
  let (h, p) := opt (d := d) p s "hints"
  let h ← match h with
    | some x => hints? x
    | none => some (.regular 0)
  let (ls, p) ← natListMem (d := d) p s "levelParams"
  let (n, p) ← natMem (d := d) p s "name"
  let (safety, p) ← strMem (d := d) p s "safety"
  let (t, p) ← natMem (d := d) p s "type"
  let (x, p) ← natMem (d := d) p s "value"
  done p s
  return .defn ⟨n, ls, t⟩ x h safety

def thm? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let p ← allOpt (d := d) p s
  let (c, p) ← cv (d := d) p s
  let (x, p) ← natMem (d := d) p s "value"
  done p s
  return .thm c x

def opaq? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let p ← allOpt (d := d) p s
  let (u, p) ← boolMem (d := d) p s "isUnsafe"
  let (c, p) ← cv (d := d) p s
  let (x, p) ← natMem (d := d) p s "value"
  done p s
  return .opaq c x u

def axiom? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let (u, p) ← boolMem (d := d) p s "isUnsafe"
  let (c, p) ← cv (d := d) p s
  done p s
  return .ax c u

def quot? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let (k, p) ← strMem (d := d) p s "kind"
  let (c, p) ← cv (d := d) p s
  done p s
  return .quot c k

def rule? (v : d.Node) : Option RuleRec := do
  let (p, s) ← first v
  let (c, p) ← natMem (d := d) p s "ctor"
  let (n, p) ← natMem (d := d) p s "nfields"
  let (r, p) ← natMem (d := d) p s "rhs"
  done p s
  return ⟨c, n, r⟩

def indCtor? (v : d.Node) : Option IndCtorRec := do
  let (p, s) ← first v
  let (ci, p) := opt (d := d) p s "cidx"
  let ci ← match ci with
    | some x => (nat? x).map some
    | none => some none
  let (ind, p) := opt (d := d) p s "induct"
  let ind ← match ind with
    | some x => (nat? x).map some
    | none => some none
  let (u, p) ← boolMem (d := d) p s "isUnsafe"
  let (ls, p) ← natListMem (d := d) p s "levelParams"
  let (n, p) ← natMem (d := d) p s "name"
  let (nf, p) ← natMem (d := d) p s "numFields"
  let (np, p) ← natMem (d := d) p s "numParams"
  let (t, p) ← natMem (d := d) p s "type"
  done p s
  return { cv := ⟨n, ls, t⟩, isUnsafe := u, numFields := nf, numParams := np,
           cidx := ci, induct := ind }

def indRec? (v : d.Node) : Option IndRecRec := do
  let (p, s) ← first v
  let (all, p) ← natListMem (d := d) p s "all"
  let (u, p) ← boolMem (d := d) p s "isUnsafe"
  let (k, p) ← boolMem (d := d) p s "k"
  let (ls, p) ← natListMem (d := d) p s "levelParams"
  let (n, p) ← natMem (d := d) p s "name"
  let (ni, p) ← natMem (d := d) p s "numIndices"
  let (nmi, p) ← natMem (d := d) p s "numMinors"
  let (nmo, p) ← natMem (d := d) p s "numMotives"
  let (np, p) ← natMem (d := d) p s "numParams"
  let (rs, p) ← objListMem (d := d) rule? p s "rules"
  let (t, p) ← natMem (d := d) p s "type"
  done p s
  return { cv := ⟨n, ls, t⟩, isUnsafe := u, k, numIndices := ni, numMinors := nmi,
           numMotives := nmo, numParams := np, rules := rs, all }

/-- An optional Boolean member. -/
@[inline] def optBool (p s : Nat) (k : @& String) : Option (Option Bool × Nat) :=
  match opt (d := d) p s k with
  | (some x, p) => (bool? x).map fun b => (some b, p)
  | (none, p) => some (none, p)

def indType? (v : d.Node) : Option IndTypeRec := do
  let (p, s) ← first v
  let (all, p) ← natListMem (d := d) p s "all"
  let (cs, p) ← natListMem (d := d) p s "ctors"
  let (hasEta, p) ← optBool (d := d) p s "hasEta"
  let (hasLargeElim, p) ← optBool (d := d) p s "hasLargeElim"
  let (hasProjections, p) ← optBool (d := d) p s "hasProjections"
  let (isImpredicative, p) ← optBool (d := d) p s "isImpredicative"
  let (isK, p) ← optBool (d := d) p s "isK"
  let (isRec, p) ← boolMem (d := d) p s "isRec"
  let (_, p) ← optBool (d := d) p s "isReflexive"
  let (u, p) ← boolMem (d := d) p s "isUnsafe"
  let (ls, p) ← natListMem (d := d) p s "levelParams"
  let (n, p) ← natMem (d := d) p s "name"
  let (ni, p) ← natMem (d := d) p s "numIndices"
  let (nn, p) ← natMem (d := d) p s "numNested"
  let (np, p) ← natMem (d := d) p s "numParams"
  let (t, p) ← natMem (d := d) p s "type"
  done p s
  return { cv := ⟨n, ls, t⟩, ctors := cs, isRec, isUnsafe := u, numIndices := ni,
           numNested := nn, numParams := np, all, isImpredicative, isK, hasProjections,
           hasEta, hasLargeElim }

def inductive? (v : d.Node) : Option DeclRec := do
  let (p, s) ← first v
  let p ← allOpt (d := d) p s
  let (cs, p) ← objListMem (d := d) indCtor? p s "ctors"
  let (_, p) ← optBool (d := d) p s "isUnsafe"
  let (rs, p) ← objListMem (d := d) indRec? p s "recs"
  let (ts, p) ← objListMem (d := d) indType? p s "types"
  done p s
  return .ind ts cs rs

/-! ### Lines -/

/-- The index member of a two-member line, at `p`: its kind (`0` for
`ie`, `1` for `il`, `2` for `in`) and value; `none` if the key at `p`
is no index key. -/
@[inline] def indexAt (p : Nat) : Option (Nat × d.Node) :=
  let k := JsonLib.Internal.node d p
  let v := JsonLib.Internal.node d (p + 1)
  if k.isString "ie" then some (0, v)
  else if k.isString "il" then some (1, v)
  else if k.isString "in" then some (2, v)
  else none

/-- The record of an indexed line: index kind `ik`, index `i`, payload
key node `k` and value `v`. -/
def indexed (ik i : Nat) (k v : d.Node) : Option LineRec :=
  if k.code != kString || k.second % 2 != 0 then none else
  let c := d.bytes.get! (k.start + 1)
  match ik with
  | 0 =>
    if c == 97 then (if k.isString "app" then (app? v).map (.expr i) else none)        -- a
    else if c == 108 then                                                               -- l
      if k.isString "lam" then (binder? v).map fun (n, bi, t, b) => .expr i (.lam n bi t b)
      else if k.isString "letE" then (letE? v).map (.expr i)
      else none
    else if c == 102 then                                                               -- f
      if k.isString "forallE" then
        (binder? v).map fun (n, bi, t, b) => .expr i (.forallE n bi t b)
      else none
    else if c == 99 then (if k.isString "const" then (const? v).map (.expr i) else none) -- c
    else if c == 98 then                                                                -- b
      if k.isString "bvar" then (nat? v).map fun x => .expr i (.bvar x) else none
    else if c == 115 then                                                               -- s
      if k.isString "sort" then (nat? v).map fun x => .expr i (.sort x)
      else if k.isString "strVal" then (str? v).map fun x => .expr i (.strVal x)
      else none
    else if c == 112 then (if k.isString "proj" then (proj? v).map (.expr i) else none) -- p
    else if c == 110 then                                                               -- n
      if k.isString "natVal" then (natVal? v).map fun x => .expr i (.natVal x) else none
    else none
  | 1 =>
    if k.isString "succ" then (nat? v).map fun x => .level i (.succ x)
    else if k.isString "max" then (natPair? v).map fun (a, b) => .level i (.max a b)
    else if k.isString "imax" then (natPair? v).map fun (a, b) => .level i (.imax a b)
    else if k.isString "param" then (nat? v).map fun x => .level i (.param x)
    else none
  | _ =>
    if k.isString "str" then (strName? v).map (.name i)
    else if k.isString "num" then (numName? v).map (.name i)
    else none

/-- The record of a one-member line: key node `k` and value `v`. -/
def single (k v : d.Node) : Option LineRec :=
  if k.isString "def" then (defn? v).map .decl
  else if k.isString "thm" then (thm? v).map .decl
  else if k.isString "inductive" then (inductive? v).map .decl
  else if k.isString "opaque" then (opaq? v).map .decl
  else if k.isString "axiom" then (axiom? v).map .decl
  else if k.isString "quot" then (quot? v).map .decl
  else none

/-- A line read in lean4export's order, or `none` to defer. -/
def line? (n : d.Node) : Option LineRec := do
  let (p, s) ← first n
  if p < s then
    let q := JsonLib.Internal.after d.packed (p + 1)
    if q == s then single (JsonLib.Internal.node d p) (JsonLib.Internal.node d (p + 1))
    else if q < s && JsonLib.Internal.after d.packed (q + 1) == s then
      match indexAt (d := d) p with
      | some (ik, iv) =>
        indexed ik (← nat? iv) (JsonLib.Internal.node d q) (JsonLib.Internal.node d (q + 1))
      | none =>
        let (ik, iv) ← indexAt (d := d) q
        indexed ik (← nat? iv) (JsonLib.Internal.node d p) (JsonLib.Internal.node d (p + 1))
    else none
  else none

end Fast

/-- The first reader alone (`Fast.line?`): `none` where it defers. -/
def decodeLineFast (line : ByteArray) : Option LineRec := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  Fast.line? doc.root

/-- The second reader alone (`Direct.line?`): `none` where it defers. -/
def decodeLineDirect (line : ByteArray) : Option LineRec := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  Direct.line? doc.root

/-- The line through the first reader, then the second, then the tree
path: the first that answers. -/
def decodeLineWithJsonLib (line : ByteArray) : Option LineRec := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  match Fast.line? doc.root with
  | some r => some r
  | none =>
  match Direct.line? doc.root with
  | some r => some r
  | none => (toConLecheJson doc.root).bind decodeConLecheJson

def decodeLineWithConLeche (line : ByteArray) : Option LineRec :=
  let input := line ++ ByteArray.mk #[10]
  match scanLineFwd input 0 with
  | .ok record _ => some record
  | .err _ => none

def agrees (line : String) : Bool :=
  let bytes := line.toUTF8
  decide (decodeLineWithJsonLib bytes = decodeLineWithConLeche bytes)

def lines (bytes : ByteArray) : List ByteArray :=
  let rows := bytes.data.toList.splitOn 10
  let rows := if rows.getLast? == some [] then rows.dropLast else rows
  rows.map fun row => ByteArray.mk row.toArray

/-- Every line of the file: the JsonLib path, the tree path and the
proved scanner give the same record, and so does each of the two direct
readers where it answers. The result is the number of lines and the
number the first reader deferred. -/
def checkFile (path : System.FilePath) : IO (Nat × Nat) := do
  let bytes ← IO.FS.readBinFile path
  let mut checked := 0
  let mut deferred := 0
  for line in lines bytes do
    let fastRecord := decodeLineFast line
    let directRecord := decodeLineDirect line
    let jsonLibRecord := decodeLineWithJsonLib line
    let conLecheRecord := decodeLineWithConLeche line
    let treeRecord := decodeLineViaTree line
    if jsonLibRecord.isNone || conLecheRecord.isNone then
      throw <| IO.userError s!"parser rejected fixture line {checked + 1} of {path}"
    if jsonLibRecord != conLecheRecord then
      throw <| IO.userError s!"record mismatch at line {checked + 1} of {path}"
    if treeRecord != conLecheRecord then
      throw <| IO.userError s!"tree-path record mismatch at line {checked + 1} of {path}"
    if fastRecord.isSome && fastRecord != conLecheRecord then
      throw <| IO.userError s!"first-reader record mismatch at line {checked + 1} of {path}"
    if directRecord.isSome && directRecord != conLecheRecord then
      throw <| IO.userError s!"second-reader record mismatch at line {checked + 1} of {path}"
    if fastRecord.isNone then deferred := deferred + 1
    checked := checked + 1
  return (checked, deferred)

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "pass one or more NDJSON files"
  for arg in args do
    let (n, deferred) ← checkFile arg
    IO.println s!"{arg}: {n} lines agree ({deferred} deferred by the first reader)"

end JsonLibSmoke
