module

public import H30.Shift
public import H28.Finite.P988
public import H28.Finite.Cells

@[expose] public section

/-! The four maximal records for k=9 do not admit two consecutive adjacencies. -/
namespace H30.Close
open H28.Finite H28.Finite.Profile

theorem maximum {hs : List Hit} (p : Projection 9 8 8 none 0 hs) :
    weight hs ≤ 30 ∧ (weight hs = 30 → mask hs ∈ P988.band30) := by
  by_cases h : 29 ≤ weight hs
  · obtain ⟨u,hu,hw,hm⟩ := P988.included hs p h
    simp only [P988.bands,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> simp only at hw hm
    · exact ⟨by omega,fun e => by omega⟩
    · exact ⟨by omega,fun _ => hm⟩
  · exact ⟨by omega,fun e => by omega⟩

def ok (u v : Nat) : Bool :=
  !(pair 8 12 u v || pair 8 13 u v || pair 8 14 u v)

theorem exact_edge :
    ∀ u ∈ P988.band30, ∀ v ∈ P988.band30,
    ok u v = true ↔ (u=44070830348812 ∧ v=52888431236362) := by
  decide +kernel

theorem edge {l r : List Hit} (av : Avoid 8 l r) : ok (mask l) (mask r) = true := by
  simp only [ok,avoided (g:=12) av (by decide),avoided (g:=13) av (by decide),
    avoided (g:=14) av (by decide)]
  rfl

theorem excluded {l r t : List Hit}
    (p : Projection 9 8 8 none 0 l) (q : Projection 9 8 8 none 0 r)
    (s : Projection 9 8 8 none 0 t) (pq : Avoid 8 l r) (qs : Avoid 8 r t)
    (sp : Avoid 8 t l) (total : mid l + mid r + mid t = 54) : False := by
  have e := cell_budget p q (by decide) pq
  have f := cell_budget q s (by decide) qs
  have g := cell_budget s p (by decide) sp
  have a := weight_eq l
  have b := weight_eq r
  have c := weight_eq t
  rw [marks_split] at a b c
  obtain ⟨lp,lh⟩ := maximum p
  obtain ⟨rp,rh⟩ := maximum q
  obtain ⟨tp,th⟩ := maximum s
  have ls := lh (by omega)
  have rs := rh (by omega)
  have ts := th (by omega)
  have lr := (exact_edge _ ls _ rs).mp (edge pq)
  have rt := (exact_edge _ rs _ ts).mp (edge qs)
  omega

end H30.Close

namespace H30.Finite

theorem excluded {l r t : List Hit}
    (p : Projection 9 9 9 none 0 l) (q : Projection 9 9 9 none 0 r)
    (s : Projection 9 9 9 none 0 t) (pq : Avoid 9 l r) (qs : Avoid 9 r t)
    (sp : Avoid 9 t l) (total : mid l + mid r + mid t = 54) : False := by
  apply Close.excluded (shift_projection p) (shift_projection q) (shift_projection s)
    (shift_avoid pq) (shift_avoid qs) (shift_avoid sp)
  rwa [shift_mid,shift_mid,shift_mid]

end H30.Finite
