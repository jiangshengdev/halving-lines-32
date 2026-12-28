module
public import H32.Join78
public import H32.SparseTen78
@[expose] public section
namespace H30.Dry
open H30.Finite H30.Cert.Sparse.Ten78

set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem both78 : join78 highs p10_9_8 p10_9_8 = true := by decide +kernel
theorem left78 : join78 topTags nearTen p10_9_8 = true := by decide +kernel
theorem right78 : join78 topTags p10_9_8 nearTen = true := by decide +kernel

theorem no_ten78 {xs ys zs : List Hit} (D : DryCycle78 9 10 10 xs ys zs) : False :=
  close_ten78 D m10_9_8 near both78 left78 right78

end H30.Dry
