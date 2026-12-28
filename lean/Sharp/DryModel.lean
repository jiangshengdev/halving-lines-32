module

public import H30.Finite.Model
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Unrestricted weight for arbitrary local indices. The 48-bit occupancy
mask is used only on the three exceptional small profiles. Suffix credits
and mask lemmas adapted from H28.Finite.Model and H28.Finite.Weight. -/
set_option autoImplicit false
namespace H30.Finite

def Hit.bit (h : Hit) : Nat :=
  (if h.second then 24 else 0) + 8*(h.g-13) + (h.i-1)

def Hit.flag (h : Hit) : Nat :=
  if h.three && decide (0 < h.i ∧ h.i ≤ 8) then 2^h.bit else 0

def mask : List Hit → Nat
  | [] => 0
  | h :: hs => h.flag ||| mask hs

theorem Walk.perm {cs v w hs} (h : Walk cs v w hs) : v.Perm w := by
  induction h with
  | stop => exact .refl _
  | skip _ ih => exact ih
  | take swap _ _ ih => exact swap.perm.trans ih

theorem Walk.origin {cs v w hs} (h : Walk cs v w hs) {e : Hit} (mem : e ∈ hs) :
    ∃ c ∈ cs, e = c.event e.i ∧ 0 < e.i ∧ e.i < v.length := by
  induction h with
  | stop => simp at mem
  | skip _ ih =>
    obtain ⟨d,hd,q⟩ := ih mem
    exact ⟨d, List.mem_cons_of_mem _ hd, q⟩
  | @take cs c v u w hs i swap _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨c,List.mem_cons_self,rfl,swap.range⟩
    obtain ⟨d,hd,he,hp,hu⟩ := ih mem
    exact ⟨d,hd,he,hp,by rwa [swap.perm.length_eq]⟩

theorem Hit.flag_iff {e : Hit} {j : Nat} :
    e.flag.testBit j = true ↔
    (13 ≤ e.g ∧ e.g ≤ 15) ∧ (0 < e.i ∧ e.i ≤ 8) ∧ e.bit = j := by
  unfold Hit.flag Hit.three
  split <;> simp_all only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow,
    Nat.zero_testBit] <;> simp_all

theorem mask_iff {hs : List Hit} {j : Nat} :
    (mask hs).testBit j = true ↔
    ∃ e ∈ hs, (13 ≤ e.g ∧ e.g ≤ 15) ∧ (0 < e.i ∧ e.i ≤ 8) ∧ e.bit = j := by
  induction hs with
  | nil => simp [mask]
  | cons e hs ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, Hit.flag_iff, ih]
    simp

theorem Hit.bit_unique {e h : Hit}
    (ge : 13 ≤ e.g ∧ e.g ≤ 15) (ie : 0 < e.i ∧ e.i ≤ 8)
    (gh : 13 ≤ h.g ∧ h.g ≤ 15) (ih : 0 < h.i ∧ h.i ≤ 8)
    (eq : e.bit = h.bit) : e = h := by
  cases e with
  | mk s g i =>
    cases h with
    | mk t f j =>
      cases s <;> cases t <;> simp [Hit.bit] at * <;> omega

theorem mask_hit {hs : List Hit} {h : Hit}
    (gh : 13 ≤ h.g ∧ h.g ≤ 15) (ih : 0 < h.i ∧ h.i ≤ 8) :
    (mask hs).testBit h.bit = true ↔ h ∈ hs := by
  rw [mask_iff]
  constructor
  · rintro ⟨e,he,ge,ie,eq⟩
    rwa [Hit.bit_unique ge ie gh ih eq] at he
  · exact fun mem => ⟨h,mem,gh,ih,rfl⟩


def Banned (hs : List Hit) : Prop :=
  ∀ h ∈ hs, ¬ (h.g=13 ∧ h.i=2 ∨ h.g=14 ∧ (h.i=2 ∨ h.i=4) ∨ h.g=15 ∧ h.i=2)

def weight (hs : List Hit) : Nat :=
  2 * mid hs - (hs.filter (fun h => h.g == 14)).toFinset.card

theorem weight_eq (hs : List Hit) :
    weight hs + (hs.filter (fun h => h.g == 14)).toFinset.card = 2 * mid hs := by
  have a := List.toFinset_card_le (hs.filter (fun h => h.g == 14))
  rw [← List.countP_eq_length_filter] at a
  unfold weight mid
  omega

theorem weight_cons (h : Hit) (hs : List Hit) :
    weight (h::hs) = weight hs + if h.g = 14 then (if h ∈ hs then 2 else 1) else 0 := by
  have h1 := weight_eq (h::hs)
  have h2 := weight_eq hs
  simp only [mid,List.countP_cons,List.filter_cons,beq_iff_eq] at *
  by_cases g : h.g = 14
  · rw [ite_eq_left g,ite_eq_left g,List.toFinset_cons] at h1
    rw [ite_eq_left g]
    by_cases u : h ∈ hs
    · have m : h ∈ (hs.filter (fun h => h.g == 14)).toFinset := by simp [u,g]
      rw [Finset.insert_eq_of_mem m] at h1
      rw [ite_eq_left u]
      omega
    · have m : h ∉ (hs.filter (fun h => h.g == 14)).toFinset := by simp [u]
      rw [Finset.card_insert_of_notMem m] at h1
      rw [ite_eq_right u]
      omega
  · rw [ite_eq_right g,ite_eq_right g] at h1
    rw [ite_eq_right g]
    omega

def gain (seen : Bool) (h : Hit) : Nat :=
  if h.g = 14 then (if seen then 2 else 1) else 0

def seenAfter (seen : Bool) (h : Hit) : Bool := seen || (h.g == 14)

def colKey (c : Col) := (c.second,c.shift)
def Scheduled (cs : List Col) : Prop := (cs.map colKey).Nodup
instance (cs : List Col) : Decidable (Scheduled cs) := inferInstanceAs (Decidable (cs.map colKey).Nodup)

def central (c : Col) : Hit := ⟨c.second,14,14-c.shift⟩

/-- When entering a suffix inside an already active column, one more
point is earned if there is a further central hit in that column. -/
def credit (cs : List Col) (seen : Bool) (hs : List Hit) : Nat :=
  match cs with
  | [] => weight hs
  | c::_ => weight hs + if seen = true ∧ central c ∈ hs then 1 else 0

theorem credit_cold (cs : List Col) (hs : List Hit) : credit cs false hs = weight hs := by
  cases cs <;> simp [credit]

theorem credit_skip {cs c v w hs} (sched : Scheduled (c::cs)) (seen : Bool)
    (path : Walk cs v w hs) : credit (c::cs) seen hs = credit cs false hs := by
  have fresh := (List.nodup_cons.mp (show (colKey c :: cs.map colKey).Nodup from sched)).1
  have hm : central c ∉ hs := by
    intro hc
    obtain ⟨d,hd,he,hp,_⟩ := path.origin hc
    apply fresh
    apply List.mem_map.mpr
    refine ⟨d,hd,?_⟩
    simp [central,Col.event] at he hp
    simp [colKey]
    exact ⟨he.1.symm,by omega⟩
  rw [credit_cold]
  simp [credit,hm]

theorem credit_take (cs : List Col) (c : Col) (hs : List Hit)
    (seen : Bool) {i : Nat} :
    credit (c::cs) seen (c.event i :: hs) =
      gain seen (c.event i) + credit (c::cs) (seenAfter seen (c.event i)) hs := by
  simp only [credit, weight_cons (c.event i) hs, List.mem_cons, gain,seenAfter]
  by_cases g : (c.event i).g = 14
  · have eq : central c = c.event i := by
      simp [Col.event] at g
      simp [central,Col.event]
      omega
    cases seen <;> by_cases h : c.event i ∈ hs <;> simp [eq,g,h] <;> omega
  · have ne : central c ≠ c.event i := fun e => g (congrArg Hit.g e.symm)
    simp [ne,g]


end H30.Finite
