module

public import H28.Finite.Bytes
public import Sharp.JoinRowsCore

@[expose] public section

/-! Strict upper bounds for all possible final free vectors, packed in bytes.
Zero excludes the endpoint. A gain applies only to positive continuations,
detected by the carry into bit 7 of a byte after adding 127. -/
namespace H30.Align.Check
open H28.Finite.Bytes

abbrev width : Nat := 91
def clean (p : Nat) := p &&& fill width 63
def live (p : Nat) := ((clean p + fill width 127) >>> 7) &&& fill width 1
def beats (p q gain : Nat) : Bool :=
  leB width (clean q) (if gain = 0 then 0 else live q) (clean p)

variable {i gain p q : Nat}

theorem getClean (hi : i < width) (p : Nat) : get (clean p) i = score p i := by
  rw [clean,get_and,get_fill hi (by decide)];rfl

theorem getLive (hi : i < width) (pos : 0 < score p i) : get (live p) i = 1 := by
  have ok (i : Nat) (h : i < width) : get (clean p) i + get (fill width 127) i < 256 := by
    rw [get_fill h (by decide)]
    have a : get (clean p) i < 64 := get_small h
    omega
  have add : get (clean p + fill width 127) i = score p i + 127 := by
    rw [get_add (fun j lt => ok j (lt.trans hi)),Nat.mod_eq_of_lt (ok i hi),
      getClean hi, get_fill hi (by decide)]
  have bit : (get (clean p + fill width 127) i).testBit 7 = true := by
    have h := get_lt (clean p + fill width 127) i
    have verified : ∀ v : Fin 256, 128 ≤ v.val → v.val.testBit 7 = true := by decide +kernel
    exact verified ⟨_,h⟩ (by dsimp;omega)
  have id (w : Nat) : (get (w >>> 7) i).testBit 0 = (get w i).testBit 7 := by
    unfold H28.Finite.Bytes.get
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_zero,Nat.add_comm 7 (8*i)]
    rfl
  rw [← id] at bit
  rw [live,get_and,get_fill hi (by decide)]
  have b : ((get ((clean p + fill width 127) >>> 7) i) &&& 1).testBit 0 = true := by
    rw [Nat.testBit_and,bit];rfl
  have l : (get ((clean p + fill width 127) >>> 7) i &&& 1) ≤ 1 := Nat.and_le_right
  rw [Nat.testBit_zero,decide_eq_true_eq] at b
  omega

theorem beats_sound (ok : beats p q gain = true) (hi : i < width)
    (g : gain ≤ 1) (pos : 0 < score q i) : score q i + gain ≤ score p i := by
  let c := if gain = 0 then 0 else live q
  have small (j : Nat) (h : j < width) : get c j < 64 := by
    unfold c
    split
    · rw [get_eq];simp
    · rw [live,get_and,get_fill h (by decide)]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have h := leB_sound ok hi (fun _ b => get_small b) small
  have e : get c i = gain := by
    unfold c
    split
    · rw [get_eq];simp;omega
    · rw [getLive hi pos];omega
  rwa [getClean hi,getClean hi,e] at h

end H30.Align.Check
