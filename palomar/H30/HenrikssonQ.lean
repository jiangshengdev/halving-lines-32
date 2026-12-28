module



@[expose] public section

/-!
Adam Henriksson's configuration Q, in Appendix A row order, from
"A Counterexample to the Halving-Line Conjecture for Straight-Line Crossing
Minimizers" (25 December 2026), https://hexagonmath.org/2612.07622v1
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
The integer coordinates are transcribed into Lean pairs without transformation.
-/

namespace H30.Henriksson

abbrev ZPoint := Int × Int

def Q : List ZPoint :=
  [(387681678, 837215129),
   (213895655, 1342564097),
   (232278465, 1230963233),
   (1094903336, 631016955),
   (214881513, 1338032129),
   (240326393, 1304067595),
   (-15537544, 1676694082),
   (-19554696, 1682589705),
   (496210384, 522885660),
   (172740348, 459232569),
   (-38071127, 77897739),
   (-18949230, 1681705401),
   (-590294206, -1067751738),
   (-864759151, -1403870280),
   (-949235394, -1511858095),
   (-1755191872, -2921440780),
   (-3893924657, -6569011013),
   (-5170244677, -8760686337),
   (-3089903111, -5188304876),
   (659905413, 762534361),
   (745702343, 568109804),
   (789281519, 595554016),
   (-16218297, 1677726344),
   (1080589436, 671297299),
   (1035716110, 657501849),
   (1221940360, 645761755),
   (9639406828, 1615628784),
   (1248429450, 648794106),
   (1222027907, 645751937),
   (466111004, 975266951)]

def area (a b c : ZPoint) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- For distinct endpoints, only those endpoints may have zero determinant. -/
def general (a b : ZPoint) : Bool :=
  decide (a = b) || Q.all fun c => decide (area a b c ≠ 0) || decide (c = a) || decide (c = b)

def left (a b : ZPoint) : Nat :=
  (Q.filter fun c => decide (0 < area a b c)).length

/-- Reversing the pair converts the right half-plane into a left half-plane. -/
def halves (a b : ZPoint) : Bool :=
  left a b == 14 && left b a == 14

def degree (a : ZPoint) : Nat := (Q.filter (halves a)).length

theorem distinct : Q.Nodup := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem position : (Q.all fun a => Q.all (general a)) = true := by decide +kernel

-- Each unordered pair appears in both endpoint orders.
set_option maxHeartbeats 10000000 in
theorem count : (Q.map degree).sum = 140 := by decide +kernel

theorem area_ne_zero (a b c : ZPoint) (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : area a b c ≠ 0 := by
  have row := List.all_eq_true.mp position a ha
  have pair := List.all_eq_true.mp row b hb
  simp only [general, Bool.or_eq_true, decide_eq_true_eq, hab, false_or] at pair
  have triple := List.all_eq_true.mp pair c hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, hca, hcb, or_false] at triple
  exact triple

end H30.Henriksson
