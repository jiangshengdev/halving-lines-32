module

public import Sharp.W11Path

@[expose] public section

/-! Combine the eleven validated pages with the separate tests for
crossing the page boundary. -/
namespace H30.Cert.W11
open H28.Finite.Bytes H28.Finite.Rank H30.Finite
variable {i j g k h t n a b u d p q r s y z x : Nat} {v w : List Nat}


theorem combine {P Q : Plane}
    (e0 : Priced h g (page P 0) (page Q 0))
    (e1 : Priced h g (page P 1) (page Q 1))
    (e2 : Priced h g (page P 2) (page Q 2))
    (e3 : Priced h g (page P 3) (page Q 3))
    (e4 : Priced h g (page P 4) (page Q 4))
    (e5 : Priced h g (page P 5) (page Q 5))
    (e6 : Priced h g (page P 6) (page Q 6))
    (e7 : Priced h g (page P 7) (page Q 7))
    (e8 : Priced h g (page P 8) (page Q 8))
    (e9 : Priced h g (page P 9) (page Q 9))
    (e10 : Priced h g (page P 10) (page Q 10))
    (front : (List.range 10).all (frontCheck h g P) = true) : Book h g P Q := by
  refine ⟨?_,fun i hi => List.all_eq_true.mp front i (List.mem_range.mpr hi)⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10

end H30.Cert.W11
