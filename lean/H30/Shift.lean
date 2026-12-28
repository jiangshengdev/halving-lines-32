module

public import H30.Finite.Model
public import H28.Finite.Model

@[expose] public section

/-! Remove one unit of background from each side. After clipping at 15, all larger
shifts are empty. We pad both sides through 17 to align the published columns. -/
namespace H30.Finite

def dropHit (h : Hit) : H28.Finite.Hit := ⟨h.second,h.g-1,h.i⟩
def dropCol (c : Col) : H28.Finite.Col := ⟨c.second,c.shift-1,c.cap,0⟩

theorem dropWalk {cs : List Col} {v w : List Nat} {hs : List Hit}
    (h : Walk cs v w hs) (pos : ∀ c ∈ cs, 1 ≤ c.shift) :
    H28.Finite.Walk (cs.map dropCol) v w (hs.map dropHit) := by
  induction h with
  | stop => exact .stop _
  | @skip cs c v w hs next ih =>
    exact .skip (ih (fun d hd => pos d (List.mem_cons_of_mem c hd)))
  | @take cs c v u w hs i swap legal next ih =>
    have p := pos c List.mem_cons_self
    have e : dropHit (c.event i) = (dropCol c).event i := by
      simp only [dropHit,Col.event,dropCol,H28.Finite.Col.event]
      congr 1
      omega
    rw [List.map_cons,List.map_cons,e]
    refine .take ?_ ?_ (ih pos)
    · cases swap
      exact .mk _ _ (by assumption)
    · simp only [Col.allows,decide_eq_true_eq] at legal
      apply decide_eq_true
      exact ⟨legal.1,legal.2.1,by simp only [dropCol]; omega⟩

theorem shift_projection {hs : List Hit} (p : Projection 9 9 9 none 0 hs) :
    H28.Finite.Projection 9 8 8 none 0 (hs.map dropHit) := by
  have pos : (columns 9 9 9 none 0).all (fun c => decide (1 ≤ c.shift)) = true := by
    decide +kernel
  have path := dropWalk p (fun c hc => of_decide_eq_true (List.all_eq_true.mp pos c hc))
  have eq : (columns 9 9 9 none 0).map dropCol =
      H28.Finite.columns 9 8 8 none 0 := by decide +kernel
  rw [eq] at path
  exact path

theorem shift_mid (hs : List Hit) :
    H28.Finite.mid (hs.map dropHit) = mid hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    unfold H28.Finite.mid mid at *
    simp only [List.map_cons,List.countP_cons,ih,dropHit,beq_iff_eq]
    simp only [show (h.g-1=13) ↔ (h.g=14) by omega]

theorem shift_avoid {l r : List Hit} (av : Avoid 9 l r) :
    H28.Finite.Avoid 8 (l.map dropHit) (r.map dropHit) := by
  intro h hm j jm hl jr lo hi eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp jm
  simp only [dropHit] at hl jr lo hi eq ⊢
  have := av x hx y hy hl jr (by omega) (by omega) (by omega)
  omega

end H30.Finite
