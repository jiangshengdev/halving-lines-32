module
public import H32.Group78
public import Sharp.DryCells
@[expose] public section

/-! Lower every positive background by one to use the same no-free weight
and mask statements as at 30. The two extra unscored columns are skipped. -/
namespace H30.Finite
open Finset
variable {k a b : Nat} {cs ds : List Col} {hs : List Hit} {v w : List Nat}

private theorem add_head78 {ts : List Col} (p : Walk ts v w hs)
    {c : Col} (h : ts = c::cs) (f : ∀ {x y l}, Walk cs x y l → Walk ds x y l) :
    Walk (c::ds) v w hs := by
  induction p with
  | stop => contradiction
  | skip q _ => cases h;exact .skip (f q)
  | take s l _ ih => cases h;exact .take s l (ih rfl)

theorem Walk.expand78 (p : Walk cs v w hs) (sub : cs.Sublist ds) : Walk ds v w hs := by
  induction sub generalizing v w hs with
  | slnil => exact p
  | cons _ _ ih => exact .skip (ih p)
  | cons_cons _ _ ih => exact add_head78 p rfl (fun q => ih q)

def decHit78 (h : Hit) : Hit := ⟨h.second,h.g-1,h.i⟩
def decCol78 (c : Col) : Col := ⟨c.second,c.shift-1,c.cap,0⟩

theorem Walk.down78 (p : Walk cs v w hs) (pos : ∀ c ∈ cs, 1 ≤ c.shift) :
    Walk (cs.map decCol78) v w (hs.map decHit78) := by
  induction p with
  | stop => exact .stop _
  | skip q ih => exact .skip (ih fun _ h => pos _ (List.mem_cons_of_mem _ h))
  | @take cs c v u w hs i s ok _ ih =>
    have b := pos c List.mem_cons_self
    have e : decHit78 (c.event i) = (decCol78 c).event i := by
      simp only [decHit78,Col.event,decCol78]
      congr 1
      omega
    rw [List.map_cons,List.map_cons,e]
    refine .take s ?_ (ih pos)
    simp only [Col.allows,decide_eq_true_eq] at ok
    apply decide_eq_true
    refine ⟨ok.1,ok.2.1,?_⟩
    simp only [decCol78]
    omega

theorem side_down78 (k : Nat) {a : Nat} (pos : 1 ≤ a) (s : Bool) :
    ((side k a k 0 s).map decCol78).Sublist (side k (a-1) k 0 s) := by
  simp only [side,List.map_map,Function.comp_def,decCol78,ite_self]
  have eq : (fun e : Nat => (⟨s,a+e-1,k,0⟩ : Col)) = (fun e => (⟨s,a-1+e,k,0⟩ : Col)) := by
    funext e
    congr 1
    omega
  rw [eq]
  exact (List.range_sublist.mpr (by omega : 18-a ≤ 18-(a-1))).map _

theorem Projection.down78 (p : Projection k a b none 0 hs) (l : 1 ≤ a) (r : 1 ≤ b) :
    Projection k (a-1) (b-1) none 0 (hs.map decHit78) := by
  have pos : ∀ c ∈ columns k a b none 0, 1 ≤ c.shift := by
    intro c hc
    simp only [columns,List.mem_append,List.mem_reverse,side,List.mem_map] at hc
    rcases hc with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> simp only <;> omega
  apply (Walk.down78 p pos).expand78
  unfold columns
  rw [List.map_append,List.map_reverse]
  exact (side_down78 k l false).append (side_down78 k r true).reverse

theorem mid_down78 (hs : List Hit) : mid (hs.map decHit78) = middle78 hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    unfold mid middle78 at *
    simp only [List.map_cons,List.countP_cons,ih,decHit78,beq_iff_eq]
    simp only [show h.g-1=14 ↔ h.g=15 by omega]

theorem centers_down78 (hs : List Hit) (s : Bool) :
    (centers s (hs.map decHit78)).card = (Budget78.occupied s hs).card := by
  have h : (centers s (hs.map decHit78)).image Hit.i = Budget78.occupied s hs := by
    ext i
    simp only [mem_image,mem_centers,List.mem_map,Budget78.occupied,List.mem_toFinset,
      List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨⟨x,hx,rfl⟩,g,t⟩,rfl⟩
      exact ⟨x,⟨hx,t,by simp only [decHit78] at g;omega⟩,rfl⟩
    · rintro ⟨x,⟨hx,t,g⟩,rfl⟩
      exact ⟨_,⟨⟨x,hx,rfl⟩,by simp [decHit78,g],t⟩,rfl⟩
  rw [← h,card_image_of_injOn (center_index_inj _ _)]

theorem weight_down78 (hs : List Hit) :
    weight (hs.map decHit78) = Budget78.weight hs := by
  have h := centers_weight (hs.map decHit78)
  rw [mid_down78,centers_down78,centers_down78] at h
  unfold Budget78.weight
  omega

end H30.Finite

namespace H30.Budget78
open H30.Finite
variable {k a b e f n : Nat}

theorem use_weight78 (l : 1 ≤ a) (r : 1 ≤ b) (w : Dry.WCap k (a-1) (b-1) n) :
    Limit k a b 0 e f n := by
  intro x hs h
  have hx := List.length_eq_zero_iff.mp h.size
  subst x
  have fee : fees k a b [] = 0 := by rfl
  rw [fee,Nat.add_zero,← weight_down78]
  exact w (h.projection.down78 l r)

end H30.Budget78
