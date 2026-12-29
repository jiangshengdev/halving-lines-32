module

public meta import Lean.Elab.Term
public meta import DictionaryBlock

/-! Decode untrusted candidate prices as closed terms in the language of
natural numbers. References share repeated intervals of the price arrays.
No code in this module establishes a bound. See tools/pages.py for a
separate decoder and the comparison against the original input digests. -/

public meta section
namespace PageReader
open Lean

private abbrev Table := Array (String × Expr)

private def word (bytes : ByteArray) (i : Nat) : Nat :=
  bytes[i]!.toNat + 256 * (bytes[i+1]!.toNat +
    256 * (bytes[i+2]!.toNat + 256 * bytes[i+3]!.toNat))

private def little (bytes : ByteArray) (pos n : Nat) : Nat := Id.run do
  let mut acc := 0
  for j in [:n] do
    acc := acc * 256 + bytes[pos+n-1-j]!.toNat
  return acc

/-- Nodes in dependency order, followed by named roots. A leaf stores
little-endian bytes. A join concatenates a low and a high byte string.
Widths count even the zero bytes at the high end. -/
private def decode (b : ByteArray) : IO Table := do
  let count := word b 0
  let mut pos := 4
  let mut nodes : Array (Nat × Expr) := Array.mkEmpty count
  for i in [:count] do
    let n := word b pos
    pos := pos + 4
    if n == 0 then
      let lo := word b pos
      let hi := word b (pos+4)
      unless lo < i && hi < i do throw (IO.userError "forward page reference")
      let (l, x) := nodes[lo]!
      let (h, y) := nodes[hi]!
      let shifted := mkApp2 (mkConst ``Nat.shiftLeft) y (mkRawNatLit (8*l))
      nodes := nodes.push (l+h, mkApp2 (mkConst ``Nat.add) x shifted)
      pos := pos + 8
    else
      unless n ≤ 720 && pos+n ≤ b.size do throw (IO.userError "invalid leaf")
      nodes := nodes.push (n, mkRawNatLit (little b pos n))
      pos := pos + n
  let roots := word b pos
  pos := pos + 4
  let mut table : Table := #[]
  for _ in [:roots] do
    let len := word b pos
    pos := pos + 4
    let some k := String.fromUTF8? (b.extract pos (pos+len))
      | throw (IO.userError "invalid key")
    pos := pos + len
    let idx := word b pos
    unless idx < count do throw (IO.userError "invalid page root")
    table := table.push (k, nodes[idx]!.2)
    pos := pos + 4
  unless pos == b.size do throw (IO.userError "trailing page bytes")
  return table

private initialize lastTable : IO.Ref (Option (System.FilePath × Table)) ← IO.mkRef none

/-- The original generator's path is a key only. No generated or cached
files are used. Read the adjacent dictionary once per source file. -/
def read (src : String) (key : String) : IO Expr := do
  let path := System.FilePath.mk src
  let some name := path.fileStem | throw (IO.userError "missing source name")
  let dir := path.parent.getD "."
  let compressed := dir.fileName == some "H32"
  let pack := dir / "Pages" / (name ++ (if compressed then ".lz4" else ".bin"))
  let load : IO Table := do
    let bytes ← IO.FS.readBinFile pack
    let data ← if compressed then DictionaryBlock.unpack bytes else pure bytes
    decode data
  let table ← do
    if let some (p, t) ← lastTable.get then
      if p == pack then pure t
      else
        let t ← load
        lastTable.set (some (pack, t))
        pure t
    else
      let t ← load
      lastTable.set (some (pack, t))
      pure t
  let some (_, e) := table.find? (fun x => x.1 == key)
    | throw (IO.userError s!"missing price {key}")
  return e

end PageReader
