module
public import H32.Guard78
@[expose] public section

/-! Count mixed centers and first uses of internal central cells. A mixed
neighbor can release the guard once. Internal neighbors preserve it. -/
namespace H30.Leg
noncomputable section
open Finset
open scoped Classical
variable {α : Type} {s : Finset α} (D : Leg s)
variable {U V : Finset α} {x y : α} {t : Nat}

def books78 (U V : Finset α) (t : Nat) : Nat :=
  (D.seen78 U t).card + (D.seen78 V t).card

theorem guard78_center (d : Disjoint U V) (o : Outward D U) (v : Outward D.rev V)
    (e : D.step t x y) (g : D.rank t y = 15) :
    hit (D.guard78 U V t) + D.atom (mid78 U V) t + D.books78 U V (t+1) ≤
      hit (D.guard78 U V (t+1)) + D.atom (side78 U V) t + D.books78 U V t := by
  rw [hit_yes (D.guard78_after o v e g),D.atom_step e]
  unfold books78 mid78
  rw [D.seen78_succ,D.seen78_succ,D.core78_of_step e,D.core78_of_step e,g]
  by_cases l : x ∈ U ∧ y ∈ U
  · have no : x ∉ V := disjoint_left.mp d l.1
    have neg : ¬mix78 U V x y := fun h => h.1 l
    simp only [neg,false_and,hit_no (not_false),l.1,l.2,no,true_and,ite_true,ite_false]
    by_cases before : D.guard78 U V t
    · have inside := (D.guard78_before o v e g before).resolve_right (fun h => no h.1)
      rw [hit_yes before,insert_eq_of_mem inside.2.2]
      omega
    · rw [hit_no before]
      have := card_insert_le (D.front U 15 t) (D.seen78 U t)
      omega
  by_cases r : x ∈ V ∧ y ∈ V
  · have no : x ∉ U := disjoint_left.mp d.symm r.1
    have neg : ¬mix78 U V x y := fun h => h.2 r
    simp only [neg,false_and,hit_no (not_false),r.1,r.2,no,true_and,ite_true,ite_false]
    by_cases before : D.guard78 U V t
    · have inside := (D.guard78_before o v e g before).resolve_left (fun h => no h.1)
      rw [hit_yes before,insert_eq_of_mem inside.2.2]
      omega
    · rw [hit_no before]
      have := card_insert_le (D.front V 15 t) (D.seen78 V t)
      omega
  have free : ¬D.guard78 U V t := by
    intro h
    rcases D.guard78_before o v e g h with ⟨a,b,_⟩|⟨a,b,_⟩
    · exact l ⟨a,b⟩
    · exact r ⟨a,b⟩
  have m : mix78 U V x y := ⟨l,r⟩
  simp only [and_true,l,r,m,ite_false,hit_no free,hit_yes trivial]
  omega

theorem guard78_step (d : Disjoint U V) (o : Outward D U) (v : Outward D.rev V)
    (ht : t < D.len) :
    hit (D.guard78 U V t) + D.atom (mid78 U V) t + D.books78 U V (t+1) ≤
      hit (D.guard78 U V (t+1)) + D.atom (side78 U V) t + D.books78 U V t := by
  by_cases h : ∃ x y, D.step t x y ∧ D.rank t y = 15
  · obtain ⟨x,y,e,g⟩ := h
    exact D.guard78_center d o v e g
  have off : ∀ x y, D.step t x y → D.rank t y ≠ 15 :=
    fun x y e g => h ⟨x,y,e,g⟩
  have no : D.atom (mid78 U V) t = 0 :=
    hit_no fun ⟨x,y,e,_,g⟩ => off x y e g
  unfold books78
  rw [no,D.no78 off,D.no78 off]
  by_cases side : ∃ x y, D.step t x y ∧ side78 U V x y (D.rank t y)
  · have one : D.atom (side78 U V) t = 1 := hit_yes side
    have := hit_le (D.guard78 U V t)
    omega
  have := hit_mono (D.quiet78 d ht off fun x y e n => side ⟨x,y,e,n⟩)
  omega

theorem first78 (d : Disjoint U V) (o : Outward D U) (v : Outward D.rev V) :
    D.mass (mid78 U V) + D.books78 U V D.len ≤ D.mass (side78 U V) + 1 := by
  have h (n : Nat) (hn : n ≤ D.len) :
      span 0 n (D.atom (mid78 U V)) + D.books78 U V n ≤
        span 0 n (D.atom (side78 U V)) + hit (D.guard78 U V n) := by
    induction n with
    | zero => simp [books78,seen78]
    | succ n ih =>
      rw [span.succ (Nat.zero_le _),span.succ (Nat.zero_le _)]
      have := D.guard78_step d o v hn
      have := ih (by omega)
      omega
  unfold mass
  have := h D.len le_rfl
  have := hit_le (D.guard78 U V D.len)
  omega

theorem partition78 (d : Disjoint U V) (p : Nat → Prop) :
    D.count p = D.internal U p + D.internal V p +
      D.mass (fun x y g => mix78 U V x y ∧ p g) := by
  unfold count internal mass
  rw [← span.add (Nat.zero_le _),← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases h : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := h
    simp only [D.atom_step e]
    by_cases l : x ∈ U ∧ y ∈ U
    · have no := disjoint_left.mp d l.1
      simp [mix78,l.1,l.2,no,hit]
    by_cases r : x ∈ V ∧ y ∈ V
    · have no := disjoint_left.mp d.symm r.1
      simp [mix78,r.1,r.2,no,hit]
    simp only [← and_assoc,l,r,mix78,not_false_eq_true,true_and,false_and,hit_no not_false,
      Nat.zero_add]
  · simp only [D.atom_idle h,Nat.add_zero]

theorem area78 (d : Disjoint U V) :
    D.volume 13 = D.area U 13 + D.area V 13 +
      D.mass (mid78 U V) + D.mass (side78 U V) := by
  have h := D.partition78 d (wide 13)
  have eq : D.count (wide 13) = D.volume 13 := by
    simpa only [count,volume,gate,true_and] using D.wide_card 13 (fun _ _ => True)
  rw [eq] at h
  unfold area
  rw [h,Nat.add_assoc (_+_)]
  congr 1
  unfold mass
  rw [← span.add (Nat.zero_le _)]
  apply span.ext (Nat.zero_le _)
  intro t _ _
  by_cases s : ∃ x y, D.step t x y
  · obtain ⟨x,y,e⟩ := s
    by_cases m : mix78 U V x y
    · by_cases a : D.rank t y = 15
      · simp [D.atom_step e,wide,mid78,side78,m,a,hit]
      · simp only [D.atom_step e,wide,mid78,side78,m,true_and,hit_no a,Nat.zero_add]
        apply hit_ext
        omega
    · simp [D.atom_step e,wide,mid78,side78,m,hit]
  · simp only [D.atom_idle s,Nat.add_zero]

theorem weight78 (d : Disjoint U V) (o : Outward D U) (v : Outward D.rev V) :
    2 * D.gate 15 + D.area U 13 + D.area V 13 + D.books78 U V D.len ≤
      D.volume 13 + 1 + 2 * (D.inside U 15 + D.inside V 15) := by
  have := D.first78 d o v
  have := D.area78 d
  have mid : D.gate 15 = D.inside U 15 + D.inside V 15 + D.mass (mid78 U V) :=
    D.partition78 d (fun g => g=15)
  omega

end
end H30.Leg
