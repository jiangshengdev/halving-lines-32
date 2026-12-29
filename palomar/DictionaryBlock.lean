module
public import Init

/-! Read a bounded LZ4 block with a four-byte little-endian output size.
The output is a dictionary of candidate numerals, never compiled code. -/
public section
namespace DictionaryBlock

private def lengthAt (b : ByteArray) (start base : Nat) : IO (Nat × Nat) := do
  if base < 15 then return (base, start)
  let mut i := start
  let mut n := base
  while i < b.size do
    let v := b[i]!.toNat
    i := i + 1
    n := n + v
    if v < 255 then return (n, i)
  throw (IO.userError "missing length")

def unpack (b : ByteArray) : IO ByteArray := do
  unless b.size ≥ 5 do throw (IO.userError "short block")
  let size := b[0]!.toNat + 256 * (b[1]!.toNat + 256 * (b[2]!.toNat + 256 * b[3]!.toNat))
  unless size ≤ 67108864 do throw (IO.userError "oversized dictionary")
  let mut out := ByteArray.emptyWithCapacity size
  let mut i := 4
  while i < b.size do
    let token := b[i]!.toNat
    let (n, p) ← lengthAt b (i+1) (token / 16)
    unless p+n ≤ b.size && out.size+n ≤ size do throw (IO.userError "invalid literal run")
    for j in [p:p+n] do
      out := out.push b[j]!
    i := p+n
    if i == b.size then break
    unless i+2 ≤ b.size do throw (IO.userError "missing match offset")
    let off := b[i]!.toNat + 256 * b[i+1]!.toNat
    let (extra, q) ← lengthAt b (i+2) (token % 16)
    unless 0 < off && off ≤ out.size && out.size+extra+4 ≤ size do
      throw (IO.userError "invalid match")
    for _ in [0:extra+4] do
      let v := out[out.size-off]!
      out := out.push v
    i := q
  unless out.size == size do throw (IO.userError "wrong dictionary size")
  return out

end DictionaryBlock
