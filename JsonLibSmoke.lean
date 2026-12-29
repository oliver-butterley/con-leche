import JsonLib
import ConLeche.Verify.Scan.Spec.Schema
import ConLeche.Frontend.Scan.Scanner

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

def decodeLineWithJsonLib (line : ByteArray) : Option LineRec := do
  let options : JsonLib.ReadOptions := { repeatedNames := .keepAll }
  let doc ← (JsonLib.Doc.parseBytes line options).toOption
  let value ← toConLecheJson doc.root
  decodeLine value

def decodeLineWithConLeche (line : ByteArray) : Option LineRec :=
  let input := line ++ ByteArray.mk #[10]
  match scanLineFwd input 0 with
  | .ok record _ => some record
  | .err _ => none

def agrees (line : String) : Bool :=
  let bytes := line.toUTF8
  decide (decodeLineWithJsonLib bytes = decodeLineWithConLeche bytes)

#guard decodeLineWithJsonLib "{\"meta\":{}}".toUTF8 == some .header
#guard decodeLineWithJsonLib "{\"in\":-0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8 ==
  some (.name 0 (.str 0 "x"))
#guard decodeLineWithJsonLib "{\"ie\":7,\"natVal\":\"12345678901234567890\"}".toUTF8 ==
  some (.expr 7 (.natVal 12345678901234567890))
#guard decodeLineWithJsonLib "{\"ie\":8,\"byteArrayVal\":\"00af10\"}".toUTF8 ==
  some (.expr 8 (.byteArrayVal ⟨#[0x00, 0xAF, 0x10]⟩))
#guard decodeLineWithJsonLib "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":3,\"safety\":\"safe\",\"hints\":\"opaque\"}}".toUTF8 ==
  some (.decl (.defn ⟨1, [], 2⟩ 3 .opaque "safe"))
#guard agrees "{\"in\":-0,\"str\":{\"pre\":0,\"str\":\"x\"}}"
#guard agrees "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}"
#guard agrees "{\"in\":1e0,\"str\":{\"pre\":0,\"str\":\"x\"}}"
#guard agrees "{\"meta\":{},\"meta\":{}}"
#guard (decodeLineWithJsonLib "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8).isNone
#guard (decodeLineWithConLeche "{\"in\":1.0,\"str\":{\"pre\":0,\"str\":\"x\"}}".toUTF8).isNone
#guard (decodeLineWithJsonLib "{\"meta\":{},\"meta\":{}}".toUTF8).isNone
#guard (decodeLineWithConLeche "{\"meta\":{},\"meta\":{}}".toUTF8).isNone
#guard agrees "{\"meta\":{\"k\":1,\"k\":2}}"
#guard decodeLineWithJsonLib "{\"meta\":{\"k\":1,\"k\":2}}".toUTF8 == some .header
#guard decodeLineWithConLeche "{\"meta\":{\"k\":1,\"k\":2}}".toUTF8 == some .header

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
    if jsonLibRecord.isNone || conLecheRecord.isNone then
      throw <| IO.userError s!"parser rejected fixture line {checked + 1} of {path}"
    if jsonLibRecord != conLecheRecord then
      throw <| IO.userError s!"record mismatch at line {checked + 1} of {path}"
    checked := checked + 1
  return checked

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "pass one or more NDJSON files"
  for arg in args do
    let n ← checkFile arg
    IO.println s!"{arg}: {n} lines agree"

end JsonLibSmoke

def main (args : List String) : IO Unit := JsonLibSmoke.main args
