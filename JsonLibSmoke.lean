module

public import JsonLib.Doc
public import JsonLib.Internal.Cursor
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

/-- The options of every JsonLib path here: the reference, the fallback and the cursor (`Cursor.options`), so that
`JsonLib.Internal.Cursor.fits` is decided on the options that the fallback uses. -/
def readOptions : JsonLib.ReadOptions := { repeatedNames := .keepAll }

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
  let options := readOptions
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

/-! ## Reading a line in one pass

The cursor reader reads a line from the text itself, in one pass, with JsonLib's cursor
(`JsonLib.Internal.Cursor`): it expects the members of each object in lean4export's order, as
`Fast` does, but reads each value as it goes, with no document and no copy of the line. It gives
up (`none`) on every line that `Fast` defers, and also on a name or a `binderInfo` with an
escape, and on a number with a sign. The caller then reads that line by `decodeLineWithJsonLib`,
so the record is the same whichever reads it. -/

namespace Cursor

open JsonLib.Internal (TextReader TextResult skipWs stringEnd stringFromText boolFromText lt_size)
open JsonLib.Internal.Cursor

/-- The options of the reference path. -/
def options : JsonLib.ReadOptions := readOptions

@[inline] def nat : TextReader Nat := natAt
@[inline] def nats : TextReader (List Nat) := natsAt

/-- `natMem`: the member `s` next, a plain natural number. -/
@[inline] def natF {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (p : USize) (first : Bool) (s : @& String)
    (k : Nat → USize → TextResult β) : TextResult β := field nat o a p first s k

@[inline] def natsF {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (p : USize) (first : Bool) (s : @& String)
    (k : List Nat → USize → TextResult β) : TextResult β := field nats o a p first s k

@[inline] def boolF {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (p : USize) (first : Bool) (s : @& String)
    (k : Bool → USize → TextResult β) : TextResult β := field boolFromText o a p first s k

@[inline] def strF {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (p : USize) (first : Bool) (s : @& String)
    (k : String → USize → TextResult β) : TextResult β := field stringFromText o a p first s k

/-- A `binderInfo`, without escapes. -/
@[inline] def binderInfo : TextReader BinderInfoRec := fun _ a i =>
  let c := peekStr a i
  if c == 100 then let e := stringIs a i "default"; if e = 0 then .fail else .ok .default e
  else if c == 105 then
    let e := stringIs a i "implicit"
    if e ≠ 0 then .ok .implicit e
    else let e := stringIs a i "instImplicit"; if e = 0 then .fail else .ok .instImplicit e
  else if c == 115 then let e := stringIs a i "strictImplicit"; if e = 0 then .fail else .ok .strictImplicit e
  else .fail
where
  /-- The first byte inside the string after `i`. -/
  peekStr (a : @& ByteArray) (i : USize) : UInt8 :=
    let j := JsonLib.Internal.skipWs a i + 1
    if h : j < a.usize then a.uget j (lt_size h) else 0

/-! ### Payloads -/

def app : TextReader ExprRec := fun o a i =>
  obj a i fun p => natF o a p true "arg" fun x p => natF o a p false "fn" fun f p => close a p (.app f x)

@[inline] def binder {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (i : USize)
    (k : Nat → BinderInfoRec → Nat → Nat → β) : TextResult β :=
  obj a i fun p =>
  field binderInfo o a p true "binderInfo" fun bi p =>
  natF o a p false "body" fun b p =>
  natF o a p false "name" fun n p =>
  natF o a p false "type" fun t p =>
  close a p (k n bi t b)

def forallE : TextReader ExprRec := fun o a i => binder o a i fun n bi t b => .forallE n bi t b
def lam : TextReader ExprRec := fun o a i => binder o a i fun n bi t b => .lam n bi t b

def const : TextReader ExprRec := fun o a i =>
  obj a i fun p => natF o a p true "name" fun n p => natsF o a p false "us" fun us p => close a p (.const n us)

def letE : TextReader ExprRec := fun o a i =>
  obj a i fun p =>
  natF o a p true "body" fun b p =>
  natF o a p false "name" fun n p =>
  optField boolFromText o a p false "nondep" fun nd p _ =>
  natF o a p false "type" fun t p =>
  natF o a p false "value" fun x p =>
  close a p (.letE n t x b (nd.getD false))

def proj : TextReader ExprRec := fun o a i =>
  obj a i fun p =>
  natF o a p true "idx" fun ix p =>
  natF o a p false "struct" fun st p =>
  natF o a p false "typeName" fun t p =>
  close a p (.proj t ix st)

def strName : TextReader NameRec := fun o a i =>
  obj a i fun p => natF o a p true "pre" fun pre p => strF o a p false "str" fun x p => close a p (.str pre x)

def numName : TextReader NameRec := fun o a i =>
  obj a i fun p => natF o a p true "i" fun x p => natF o a p false "pre" fun pre p => close a p (.num pre x)

def natPair : TextReader (Nat × Nat) := fun o a i =>
  match nats o a i with
  | .ok [x, y] e => .ok (x, y) e
  | _ => .fail

/-- A `natVal` literal: a string of decimal digits with no escape, as `Fast.natVal?` reads it. -/
def natVal : TextReader Nat := fun _ a i =>
  let j := JsonLib.Internal.skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x22 then
      let v := stringEnd a (j + 1) false
      let e := (v / 2).toUSize
      if i < e ∧ v % 2 = 0 then
        let s := (j + 1).toNat
        let t := v / 2 - 1
        if s < t then
          match Direct.digitsFrom a s t 0 with
          | some x => .ok x e
          | none => .fail
        else .fail
      else .fail
    else .fail
  else .fail

/-! ### Declarations -/

/-- `levelParams`, `name`, `type`, after a value. -/
@[inline] def cv {β : Type} (o : JsonLib.ReadOptions) (a : @& ByteArray) (p : USize) (first : Bool)
    (k : CVRec → USize → TextResult β) : TextResult β :=
  natsF o a p first "levelParams" fun ls p =>
  natF o a p false "name" fun n p =>
  natF o a p false "type" fun t p =>
  k ⟨n, ls, t⟩ p

def hints : TextReader HintsRec := fun o a i =>
  let c := peek a i
  if c == 0x22 then
    let e := stringIs a i "abbrev"
    if e ≠ 0 then .ok .abbrev e
    else let e := stringIs a i "opaque"; if e = 0 then .fail else .ok .opaque e
  else obj a i fun p => natF o a p true "regular" fun n p => close a p (.regular n)

def defn : TextReader DeclRec := fun o a i =>
  obj a i fun p =>
  optField nats o a p true "all" fun _ p first =>
  optField hints o a p first "hints" fun h p first =>
  natsF o a p first "levelParams" fun ls p =>
  natF o a p false "name" fun n p =>
  strF o a p false "safety" fun safety p =>
  natF o a p false "type" fun t p =>
  natF o a p false "value" fun x p =>
  close a p (.defn ⟨n, ls, t⟩ x (h.getD (.regular 0)) safety)

def thm : TextReader DeclRec := fun o a i =>
  obj a i fun p =>
  optField nats o a p true "all" fun _ p first =>
  cv o a p first fun c p =>
  natF o a p false "value" fun x p =>
  close a p (.thm c x)

def opaq : TextReader DeclRec := fun o a i =>
  obj a i fun p =>
  optField nats o a p true "all" fun _ p first =>
  boolF o a p first "isUnsafe" fun u p =>
  cv o a p false fun c p =>
  natF o a p false "value" fun x p =>
  close a p (.opaq c x u)

def axiom_ : TextReader DeclRec := fun o a i =>
  obj a i fun p => boolF o a p true "isUnsafe" fun u p => cv o a p false fun c p => close a p (.ax c u)

def quot : TextReader DeclRec := fun o a i =>
  obj a i fun p => strF o a p true "kind" fun k p => cv o a p false fun c p => close a p (.quot c k)

def rule : TextReader RuleRec := fun o a i =>
  obj a i fun p =>
  natF o a p true "ctor" fun c p =>
  natF o a p false "nfields" fun n p =>
  natF o a p false "rhs" fun r p =>
  close a p ⟨c, n, r⟩

def indCtor : TextReader IndCtorRec := fun o a i =>
  obj a i fun p =>
  optField nat o a p true "cidx" fun ci p first =>
  optField nat o a p first "induct" fun ind p first =>
  boolF o a p first "isUnsafe" fun u p =>
  natsF o a p false "levelParams" fun ls p =>
  natF o a p false "name" fun n p =>
  natF o a p false "numFields" fun nf p =>
  natF o a p false "numParams" fun np p =>
  natF o a p false "type" fun t p =>
  close a p { cv := ⟨n, ls, t⟩, isUnsafe := u, numFields := nf, numParams := np, cidx := ci, induct := ind }

def indRec : TextReader IndRecRec := fun o a i =>
  obj a i fun p =>
  natsF o a p true "all" fun all p =>
  boolF o a p false "isUnsafe" fun u p =>
  boolF o a p false "k" fun k p =>
  natsF o a p false "levelParams" fun ls p =>
  natF o a p false "name" fun n p =>
  natF o a p false "numIndices" fun ni p =>
  natF o a p false "numMinors" fun nmi p =>
  natF o a p false "numMotives" fun nmo p =>
  natF o a p false "numParams" fun np p =>
  field (listAt rule) o a p false "rules" fun rs p =>
  natF o a p false "type" fun t p =>
  close a p { cv := ⟨n, ls, t⟩, isUnsafe := u, k, numIndices := ni, numMinors := nmi,
              numMotives := nmo, numParams := np, rules := rs, all }

def indType : TextReader IndTypeRec := fun o a i =>
  obj a i fun p =>
  natsF o a p true "all" fun all p =>
  natsF o a p false "ctors" fun cs p =>
  optField boolFromText o a p false "hasEta" fun hasEta p _ =>
  optField boolFromText o a p false "hasLargeElim" fun hasLargeElim p _ =>
  optField boolFromText o a p false "hasProjections" fun hasProjections p _ =>
  optField boolFromText o a p false "isImpredicative" fun isImpredicative p _ =>
  optField boolFromText o a p false "isK" fun isK p _ =>
  boolF o a p false "isRec" fun isRec p =>
  optField boolFromText o a p false "isReflexive" fun _ p _ =>
  boolF o a p false "isUnsafe" fun u p =>
  natsF o a p false "levelParams" fun ls p =>
  natF o a p false "name" fun n p =>
  natF o a p false "numIndices" fun ni p =>
  natF o a p false "numNested" fun nn p =>
  natF o a p false "numParams" fun np p =>
  natF o a p false "type" fun t p =>
  close a p { cv := ⟨n, ls, t⟩, ctors := cs, isRec, isUnsafe := u, numIndices := ni,
              numNested := nn, numParams := np, all, isImpredicative, isK, hasProjections,
              hasEta, hasLargeElim }

def inductive_ : TextReader DeclRec := fun o a i =>
  obj a i fun p =>
  optField nats o a p true "all" fun _ p first =>
  field (listAt indCtor) o a p first "ctors" fun cs p =>
  optField boolFromText o a p false "isUnsafe" fun _ p _ =>
  field (listAt indRec) o a p false "recs" fun rs p =>
  field (listAt indType) o a p false "types" fun ts p =>
  close a p (.ind ts cs rs)

/-! ### Lines -/

/-- The value of the member `n` of an expression line, as a record. -/
def exprPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult ExprRec :=
  let v := n.value
  let c := n.head a
  if c == 97 then (if n.is a "app" then app o a v else .fail)                                -- a
  else if c == 108 then                                                                       -- l
    if n.is a "lam" then lam o a v else if n.is a "letE" then letE o a v else .fail
  else if c == 102 then (if n.is a "forallE" then forallE o a v else .fail)                  -- f
  else if c == 99 then (if n.is a "const" then const o a v else .fail)                       -- c
  else if c == 98 then (if n.is a "bvar" then (nat.map .bvar) o a v else .fail)              -- b
  else if c == 115 then                                                                       -- s
    if n.is a "sort" then (nat.map .sort) o a v
    else if n.is a "strVal" then (stringFromText.map .strVal) o a v
    else .fail
  else if c == 112 then (if n.is a "proj" then proj o a v else .fail)                        -- p
  else if c == 110 then (if n.is a "natVal" then (natVal.map .natVal) o a v else .fail)      -- n
  else .fail

def levelPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult LevelRec :=
  let v := n.value
  if n.is a "succ" then (nat.map .succ) o a v
  else if n.is a "max" then (natPair.map fun (u, w) => .max u w) o a v
  else if n.is a "imax" then (natPair.map fun (u, w) => .imax u w) o a v
  else if n.is a "param" then (nat.map .param) o a v
  else .fail

def namePayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult NameRec :=
  let v := n.value
  if n.is a "str" then strName o a v
  else if n.is a "num" then numName o a v
  else .fail

/-- The record of a declaration, the one member `n` of its line. -/
def declPayload (o : JsonLib.ReadOptions) (a : @& ByteArray) (n : Name) : TextResult DeclRec :=
  let v := n.value
  if n.is a "def" then defn o a v
  else if n.is a "thm" then thm o a v
  else if n.is a "inductive" then inductive_ o a v
  else if n.is a "opaque" then opaq o a v
  else if n.is a "axiom" then axiom_ o a v
  else if n.is a "quot" then quot o a v
  else .fail

/-- `r`, then `k`. -/
@[inline] def andThen {α β : Type} (r : TextResult α) (k : α → USize → TextResult β) : TextResult β :=
  match r with
  | .ok x e => k x e
  | .fail => .fail

/-- The kind of a line whose payload has the name `n`: 0 an expression, 1 a level, 2 a name,
3 a declaration; 4 for anything else. Decided by the first byte and the length only; the
payload readers compare the whole name. -/
@[inline] def kindOf (a : @& ByteArray) (n : Name) : UInt8 :=
  let c := n.head a
  let l := n.length
  if c == 115 then (if l == 3 then 2 else if l == 4 && a.get! (n.start + 1).toNat == 117 then 1 else 0)
  else if c == 110 then (if l == 3 then 2 else 0)
  else if c == 109 || (c == 105 && l == 4) then 1
  else if c == 112 then (if l == 5 then 1 else 0)
  else if c == 100 || c == 116 || c == 105 || c == 111 || c == 113 then 3
  else if c == 97 then (if l == 5 then 3 else 0)
  else 0

/-- A line read in one pass, as `Fast.line?` reads it from the document. -/
def line : TextReader LineRec := fun o a i =>
  obj a i fun p =>
  let n := keyAt a p true
  if n.value = 0 then .fail else
  if n.length == 2 && n.head a == 105 then
    -- the index first: `ie`, `il` or `in`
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

end Cursor

/-- The cursor reader on the line of `b` from `start` to `stop` (the newline, or the end):
`none` where it gives up. `fits` is `JsonLib.Internal.Cursor.fits` of the options and `b`, tested by
the caller once for the buffer, so the line is read by `lineUnchecked`, which does not test it again. -/
@[inline] def decodeLineCursorAt (fits : Bool) (b : @& ByteArray) (start stop : Nat) : Option LineRec :=
  if fits then JsonLib.Internal.Cursor.lineUnchecked Cursor.line Cursor.options b start.toUSize stop.toUSize
  else none

/-- The cursor reader on a whole line: `none` where it gives up. -/
def decodeLineCursor (line : ByteArray) : Option LineRec :=
  decodeLineCursorAt (JsonLib.Internal.Cursor.fits Cursor.options line) line 0 line.size

/-- The first reader alone (`Fast.line?`): `none` where it defers. -/
def decodeLineFast (line : ByteArray) : Option LineRec := do
  let options := readOptions
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  Fast.line? doc.root

/-- The second reader alone (`Direct.line?`): `none` where it defers. -/
def decodeLineDirect (line : ByteArray) : Option LineRec := do
  let options := readOptions
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  Direct.line? doc.root

/-- The line through the first reader, then the second, then the tree
path: the first that answers. -/
def decodeLineWithJsonLib (line : ByteArray) : Option LineRec := do
  let options := readOptions
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  match Fast.line? doc.root with
  | some r => some r
  | none =>
  match Direct.line? doc.root with
  | some r => some r
  | none => (toConLecheJson doc.root).bind decodeConLecheJson

/-- The cursor reader, then `decodeLineWithJsonLib` where it gives up. -/
def decodeLineWithCursor (line : ByteArray) : Option LineRec :=
  match decodeLineCursor line with
  | some r => some r
  | none => decodeLineWithJsonLib line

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
readers and the cursor reader where it answers; the cursor reader answers
the same on the line inside the whole file as on the line alone. The
result is the number of lines, the number the first reader deferred, and
the number the cursor reader gave up on. -/
def checkFile (path : System.FilePath) : IO (Nat × Nat × Nat) := do
  let bytes ← IO.FS.readBinFile path
  let fits := JsonLib.Internal.Cursor.fits Cursor.options bytes
  let mut checked := 0
  let mut deferred := 0
  let mut cursorGaveUp := 0
  let mut pos := 0
  for line in lines bytes do
    let fastRecord := decodeLineFast line
    let directRecord := decodeLineDirect line
    let jsonLibRecord := decodeLineWithJsonLib line
    let conLecheRecord := decodeLineWithConLeche line
    let treeRecord := decodeLineViaTree line
    let cursorRecord := decodeLineCursor line
    let cursorInFile := decodeLineCursorAt fits bytes pos (pos + line.size)
    let cursorPath := decodeLineWithCursor line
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
    if cursorRecord.isSome && cursorRecord != conLecheRecord then
      throw <| IO.userError s!"cursor record mismatch at line {checked + 1} of {path}"
    if cursorInFile != cursorRecord then
      throw <| IO.userError s!"cursor in-file mismatch at line {checked + 1} of {path}"
    if cursorPath != conLecheRecord then
      throw <| IO.userError s!"cursor-path record mismatch at line {checked + 1} of {path}"
    if fastRecord.isNone then deferred := deferred + 1
    if cursorRecord.isNone then cursorGaveUp := cursorGaveUp + 1
    checked := checked + 1
    pos := pos + line.size + 1
  return (checked, deferred, cursorGaveUp)

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "pass one or more NDJSON files"
  for arg in args do
    let (n, deferred, gaveUp) ← checkFile arg
    IO.println s!"{arg}: {n} lines agree ({deferred} deferred by the first reader, {gaveUp} left by the cursor reader)"

end JsonLibSmoke
