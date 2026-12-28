module

public import Sharp.DryData

@[expose] public section

/-! Reversing a projection and complementing label values exchanges its
two faces. We retain all columns, including silent columns. -/
namespace H30.Finite

def Hit.flip (h : Hit) : Hit := ⟨!h.second,h.g,h.i⟩
def Col.flip (c : Col) : Col := ⟨!c.second,c.shift,c.cap,c.low⟩
def mirrorPath (hs : List Hit) := hs.reverse.map Hit.flip
def complement (k : Nat) (v : List Nat) := v.map fun x => k-1-x

@[simp] theorem Hit.flip_flip (h : Hit) : h.flip.flip = h := by cases h;simp [Hit.flip]
@[simp] theorem Col.flip_flip (c : Col) : c.flip.flip = c := by cases c;simp [Col.flip]
@[simp] theorem mirrorPath_twice (hs : List Hit) : mirrorPath (mirrorPath hs) = hs := by
  simp [mirrorPath, List.map_reverse,Function.comp_def]

theorem Asc.complement_swap {v u : List Nat} {i k : Nat} (swap : Asc v i u)
    (lt : ∀ x ∈ v, x < k) : Asc (complement k u) i (complement k v) := by
  cases swap with
  | @mk l r x y xy =>
    have bound : y < k := lt y (by simp)
    simp only [complement,List.map_append,List.map_cons]
    have h := Asc.mk (l.map fun a => k-1-a) (r.map fun a => k-1-a)
      (show k-1-y < k-1-x by omega)
    rwa [List.length_map] at h

namespace Walk
variable {cs : List Col} {v w : List Nat} {hs : List Hit} {c : Col} {k : Nat}

theorem last_skip (path : Walk cs v w hs) (c : Col) : Walk (cs ++ [c]) v w hs := by
  induction path with
  | stop => exact .skip (.stop _)
  | skip _ ih => exact .skip ih
  | take step ok _ ih => exact .take step ok ih

theorem last_take {u : List Nat} {i : Nat} (path : Walk cs v w hs)
    (last : cs.getLast? = some c) (step : Asc w i u) (ok : c.allows i = true) :
    Walk cs v u (hs ++ [c.event i]) := by
  induction path with
  | stop => simp at last
  | @skip cs d v w hs tail ih =>
    cases cs with
    | nil =>
      have eq : d = c := by simpa using last
      cases tail
      subst d
      exact .take step ok (.skip (.stop _))
    | cons a as => exact .skip (ih (by simpa using last) step)
  | take sw valid _ ih => exact .take sw valid (ih last step)

theorem reflected (path : Walk cs v w hs) (lt : ∀ x ∈ v, x < k) :
    Walk (cs.reverse.map Col.flip) (complement k w) (complement k v) (mirrorPath hs) := by
  induction path with
  | stop => exact .stop _
  | skip _ ih =>
    rw [List.reverse_cons,List.map_append]
    exact (ih lt).last_skip _
  | @take cs c v u w hs i sw valid _ ih =>
    have bound : ∀ x ∈ u, x < k := fun x m => lt x (sw.perm.mem_iff.mpr m)
    have prev := ih bound
    have last : ((c::cs).reverse.map Col.flip).getLast? = some c.flip := by simp
    have ext := prev.last_take last (sw.complement_swap lt) (show c.flip.allows i = true from valid)
    simpa only [mirrorPath,List.reverse_cons,List.map_append,List.map_singleton,
      show (c.event i).flip = c.flip.event i from rfl] using ext
end Walk

theorem complement_range (k : Nat) : complement k (List.range k) = (List.range k).reverse := by
  apply List.ext_getElem (by simp [complement])
  intro i _ _
  simp only [complement,List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_range]

theorem mirror_columns (k a b : Nat) :
    (columns k a b none 0).reverse.map Col.flip = columns k b a none 0 := by
  have e (side0 : Bool) (d : Nat) : (side k d k 0 side0).map Col.flip = side k d k 0 (!side0) := by
    simp only [side,List.map_map,Col.flip,Function.comp_def]
  change (side k a k 0 false ++ (side k b k 0 true).reverse).reverse.map Col.flip =
    side k b k 0 false ++ (side k a k 0 true).reverse
  rw [List.reverse_append,List.reverse_reverse,List.map_append,List.map_reverse,e,e]
  rfl

theorem Projection.mirrored {k a b hs} (p : Projection k a b none 0 hs) :
    Projection k b a none 0 (mirrorPath hs) := by
  have h := Walk.reflected p (k:=k) (fun _ m => List.mem_range.mp m)
  have rev : complement k (List.range k).reverse = List.range k := by
    change _root_.List.map _ _ = _
    rw [List.map_reverse,← show complement k (List.range k) =
      (List.range k).map (fun x => k-1-x) from rfl,complement_range,List.reverse_reverse]
  rw [mirror_columns,rev,complement_range] at h
  exact h

theorem weight_mirrored (hs : List Hit) : weight (mirrorPath hs) = weight hs := by
  have inj : Function.Injective Hit.flip := by
    intro h j eq
    simpa only [Hit.flip_flip] using congrArg Hit.flip eq
  have eq : mid (mirrorPath hs) = mid hs := by
    simp only [mid,mirrorPath,List.countP_map,List.countP_reverse,Function.comp_def,Hit.flip]
  unfold weight
  rw [eq]
  simp only [mirrorPath,List.filter_map,List.filter_reverse,Function.comp_def,Hit.flip]
  have map (l : List Hit) : (l.reverse.map Hit.flip).toFinset = l.toFinset.image Hit.flip := by
    ext h
    simp
  rw [map,Finset.card_image_of_injective _ inj]

end H30.Finite

namespace H30.Dry
open H30.Finite

theorem WCap.flip {k a b w : Nat} (p : WCap k a b w) : WCap k b a w := by
  intro hs path
  rw [←weight_mirrored hs]
  exact p path.mirrored

end H30.Dry
