module
public import H32.Shape26
@[expose] public section

/-! Compare arbitrary windows on the same 29-label sweep. The clock
increases by three every half period. Coincident marks can give empty
phases. Even clock values select the unreflected gate. -/
namespace H30.Window
variable {L : Nat} (W : Window L)

def markCount (u t : Nat) := (t+(2*W.c+2)*L-u)/L

def clock (t : Nat) := W.markCount W.a t + W.markCount W.b t + W.markCount W.c t

theorem clock_mono {t u : Nat} (h : t ≤ u) : W.clock t ≤ W.clock u := by
  unfold clock markCount
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega)))
    (Nat.div_le_div_right (by omega))

theorem markCount_shift (pos : 0 < L) {u : Nat} (h : u ≤ W.c) (t : Nat) :
    W.markCount u (t+L) = W.markCount u t + 1 := by
  have := Nat.le_mul_of_pos_right (2*W.c+2) pos
  unfold markCount
  rw [show t+L+(2*W.c+2)*L-u = t+(2*W.c+2)*L-u+L by omega,Nat.add_div_right _ pos]

theorem clock_shift (pos : 0 < L) (t : Nat) : W.clock (t+L) = W.clock t+3 := by
  unfold clock
  rw [W.markCount_shift pos (W.ab.trans W.bc),W.markCount_shift pos W.bc,
    W.markCount_shift pos le_rfl]
  omega

theorem markCount_in {t u : Nat} (lo : u ≤ t) (hi : t < u+L) :
    W.markCount u t = 2*W.c+2 := by
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul (2*W.c+2) L];omega

theorem markCount_pre {t u : Nat} (lo : u ≤ t+L) (hi : t < u) :
    W.markCount u t = 2*W.c+1 := by
  have eq : (2*W.c+2)*L = (2*W.c+1)*L+L := Nat.succ_mul _ _
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul (2*W.c+1) L];omega

theorem clock_even (pos : 0 < L) {t : Nat} (h : W.covers t) : W.clock t % 2 = 0 := by
  have := W.ab
  have := W.bc
  have := W.ca
  rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · unfold clock
    rw [W.markCount_in l (by omega),W.markCount_pre (by omega) r,
      W.markCount_pre (u:=W.c) (by omega) (by omega)]
    omega
  · rw [show t=t-L+L by omega,W.clock_shift pos]
    unfold clock
    rw [W.markCount_in (u:=W.a) (by omega) (by omega),
      W.markCount_in (u:=W.b) (by omega) (by omega),
      W.markCount_pre (u:=W.c) (by omega) (by omega)]
    omega
  · unfold clock
    rw [W.markCount_in (u:=W.a) (by omega) (by omega),
      W.markCount_in (u:=W.b) (by omega) (by omega),
      W.markCount_in l (by omega)]
    omega

end H30.Window

namespace H30.Word
noncomputable section
open scoped Classical
variable {α : Type} {s : Finset α} (w : Sweep s) (W : Window w.L)

def chosen26 (t : Nat) := 15 - W.clock t % 2

def central26 (t : Nat) := w.gate (w.chosen26 W t) t

theorem central26_period (n : s.card=29) (t : Nat) :
    w.central26 W (t+w.L) = w.central26 W t := by
  unfold central26 chosen26
  rw [W.clock_shift w.length]
  by_cases h : ∃ x y, w.step t x y
  · obtain ⟨x,y,e⟩ := h
    rw [w.gate_of_step e, w.gate_of_step ((w.step_mirror _ _ _).mpr e),w.mirror_rank e]
    apply hit_ext
    omega
  · have hn : ¬∃ x y, w.step (t+w.L) x y :=
      fun ⟨x,y,e⟩ => h ⟨y,x,(w.step_mirror _ _ _).mp e⟩
    unfold gate event
    rw [w.score_idle h,w.score_idle hn]

theorem central26_sum (n : s.card=29) (U : Window w.L) :
    U.sum (w.central26 W) = w.gates W 15 := by
  rw [U.sum_period (w.central26_period W n),← W.sum_period (w.central26_period W n)]
  exact W.sum_ext (fun t h => by simp only [central26,chosen26,W.clock_even w.length h,Nat.sub_zero])

end
end H30.Word
