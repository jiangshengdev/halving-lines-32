/- Serialize large Nat literals as closed expressions. Align subranges with
factorial permutation blocks to expose repeated subterms to LeanExport.
Every split is checked by exact reconstruction before either child is used.
Zeros at the upper end of a block do not change the shift at its parent. -/
private partial def packedNat (seen : HashMap Expr Nat) (n : Nat) : Expr := Id.run do
  if n.log2 < 5760 then
    let lit := mkRawNatLit n
    return seen.getKeyD lit lit
  let bytes := n.log2 / 8 + 1
  let unit := if bytes > 362880 then 362880
    else if bytes > 40320 then 40320
    else if bytes > 5040 then 5040
    else 720
  let shift := 8 * unit * ((bytes + unit - 1) / unit / 2)
  let low := n &&& ((1 <<< shift) - 1)
  let high := n >>> shift
  if shift == 0 || high == 0 || low + (high <<< shift) != n then
    panic! "invalid base-2 decomposition"
  let upper := mkApp2 (mkConst ``Nat.shiftLeft) (packedNat seen high) (mkRawNatLit shift)
  let value := mkApp2 (mkConst ``Nat.add) (packedNat seen low) upper
  return seen.getKeyD value value
