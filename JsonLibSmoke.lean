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

def decodeLineWithJsonLib (line : ByteArray) : Option LineRec := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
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

def checkFile (path : System.FilePath) : IO Nat := do
  let bytes ← IO.FS.readBinFile path
  let mut checked := 0
  for line in lines bytes do
    let jsonLibRecord := decodeLineWithJsonLib line
    let conLecheRecord := decodeLineWithConLeche line
    let treeRecord := decodeLineViaTree line
    if jsonLibRecord.isNone || conLecheRecord.isNone then
      throw <| IO.userError s!"parser rejected fixture line {checked + 1} of {path}"
    if jsonLibRecord != conLecheRecord then
      throw <| IO.userError s!"record mismatch at line {checked + 1} of {path}"
    if treeRecord != conLecheRecord then
      throw <| IO.userError s!"tree-path record mismatch at line {checked + 1} of {path}"
    checked := checked + 1
  return checked

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "pass one or more NDJSON files"
  for arg in args do
    let n ← checkFile arg
    IO.println s!"{arg}: {n} lines agree"

end JsonLibSmoke
