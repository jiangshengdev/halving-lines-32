module

public import H32.Left11Step0
public import H28.Finite.DataLoader

@[expose] public section

namespace H30.Cert.Left11
open W11 H30.Finite
set_option shiftLeft.threshold 67108864
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem series : Series 2 (columns 11 9 7 none 0) p0 :=
  .cons (c0.active (by decide)) (
  .cons (c1.active (by decide)) (
  .cons (c2.active (by decide)) (
  .cons (c3.active (by decide)) (
  .cons (c4.active (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.idle (by decide)) (
  .cons (c13.active (by decide)) (
  .cons (c14.active (by decide)) (
  .cons (c15.active (by decide)) (
  .cons (c16.active (by decide)) (
  .cons (c17.active (by decide)) (
  .cons (c18.active (by decide)) (
  .cons (c19.active (by decide)) (
  .nil))))))))))))))))))))

theorem bound : Dry.WCap 11 9 7 41 :=
  series.bound (by decide) (by decide +kernel)

end H30.Cert.Left11
