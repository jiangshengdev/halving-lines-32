module
public import H32.Exact77
public import H32.Measures77
public import H32.AllFrames78
@[expose] public section

/-! Equivalent formulations and the larger class of all allowable
reversal words. The real-plane maximum is proved in Exact77. -/
namespace H30
theorem Frame78.impossible78 {α : Type} {s : Finset α} {A B C : Leg s} (P : Frame78 13 A B C) :
    False :=
  P.contradiction248 bound248 Dry.closed78 Cert.W10_10_7.bound Cert.Left11.bound

end H30

namespace H32
open H30 H30.Literal Finset
open scoped Classical

theorem exact_pairs :
    IsGreatest {p : Nat | ∃ s : Finset Point, s.card=32 ∧ GeneralPosition s ∧
      (s.offDiag.filter fun z => Balanced s z.1 z.2).card = 2*p} 77 := by
  constructor
  · refine ⟨Witness77.points,Witness77.card_points,Witness77.general_position,?_⟩
    rw [ordered_pairs_eq _ Witness77.general_position,Witness77.line_count]
  · rintro p ⟨s,n,gp,m⟩
    rw [ordered_pairs_eq _ gp] at m
    have := lines_upper77 s n gp
    omega

theorem exact_words :
    IsGreatest {p : Nat | ∃ (β : Type) (a : Finset β) (u : Sweep a),
      a.card = 32 ∧ u.count (fun g => g=16) = p} 77 := by
  constructor
  · obtain ⟨w,m⟩ := Word77.attained
    exact ⟨Nat,range 32,w,card_range 32,m⟩
  · rintro _ ⟨_,_,w,n,rfl⟩
    exact w.upper77 n

theorem list_exact :
    IsGreatest {p : Nat | ∃ q : List Nat, q.length = 496 ∧
      (∀ x < 32, pos 32 q 496 x + x = 31) ∧ q.count 16 = p} 77 := by
  rw [H32.same_counts]
  exact exact_words

end H32
