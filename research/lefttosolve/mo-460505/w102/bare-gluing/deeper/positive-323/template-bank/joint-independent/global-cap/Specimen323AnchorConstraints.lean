import Init

namespace W102.Specimen323Anchors

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Addition in the first n coordinates of a little-endian ternary vector. -/
def addTrits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a%3+b%3)%3 + 3*addTrits n (a/3) (b/3)

def sumThree (a b c : Nat) : Nat := addTrits 7 (addTrits 7 a b) c

/-- These three disjoint physical triples constrain every affine placement of the nine anchors. -/
theorem equal_sum_partition :
    sumThree 0 322 416 = sumThree 243 901 1781 ∧
    sumThree 0 322 416 = sumThree 11 892 2022 := by decide

/-- The original six geometric lines have different physical signed sums. -/
theorem six_original_line_sums :
    [sumThree 0 11 243, sumThree 11 416 901, sumThree 243 416 2022,
     sumThree 0 892 1781, sumThree 322 892 901, sumThree 322 1781 2022] =
    [254, 1055, 1925, 483, 1842, 972] := by decide

def affineLine (a b c : Fin 3) : Prop := (a.val+b.val+c.val)%3=0
instance (a b c : Fin 3) : Decidable (affineLine a b c) := inferInstanceAs (Decidable ((a.val+b.val+c.val)%3=0))

/-- The six marked affine line equations alone force three identifications. -/
theorem scalar_identifications : ∀ a b c d e f g h i : Fin 3,
    affineLine a b c → affineLine b e g → affineLine c e i →
    affineLine a f h → affineLine d f g → affineLine d h i → b=f ∧ c=h ∧ d=e := by
  decide

/-- A map from the physical labels to a ternary affine coordinate space that
sends the six required lines to affine lines must identify points 11 and 892. -/
theorem affine_coordinates_identify_marked_points {ι : Type} (v : Nat → ι → Fin 3)
    (h₁ : ∀ j, affineLine (v 0 j) (v 11 j) (v 243 j))
    (h₂ : ∀ j, affineLine (v 11 j) (v 416 j) (v 901 j))
    (h₃ : ∀ j, affineLine (v 243 j) (v 416 j) (v 2022 j))
    (h₄ : ∀ j, affineLine (v 0 j) (v 892 j) (v 1781 j))
    (h₅ : ∀ j, affineLine (v 322 j) (v 892 j) (v 901 j))
    (h₆ : ∀ j, affineLine (v 322 j) (v 1781 j) (v 2022 j)) : v 11 = v 892 := by
  funext j
  exact (scalar_identifications _ _ _ _ _ _ _ _ _ (h₁ j) (h₂ j) (h₃ j) (h₄ j) (h₅ j) (h₆ j)).1

end W102.Specimen323Anchors
