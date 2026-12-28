module

public import H32.Ban11Step0
public import H28.Finite.DataLoader
public import H32.Eleven78

@[expose] public section

namespace H30.Cert.Ban11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem series : Series78 2 (columns 11 8 8 none 0) p0 :=
  .cons (c0.active78 (by decide)) (
  .cons (c4.idle78 (by decide)) (
  .cons (c4.idle78 (by decide)) (
  .cons (c4.idle78 (by decide)) (
  .cons (c4.active78 (by decide)) (
  .cons (c5.active78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.idle78 (by decide)) (
  .cons (c14.active78 (by decide)) (
  .cons (c15.active78 (by decide)) (
  .cons (c17.idle78 (by decide)) (
  .cons (c17.active78 (by decide)) (
  .cons (c19.idle78 (by decide)) (
  .cons (c19.active78 (by decide)) (
  .nil))))))))))))))))))))

theorem bound : BanCap78 :=
  series.bound (by decide) (by decide +kernel)

end H30.Cert.Ban11
