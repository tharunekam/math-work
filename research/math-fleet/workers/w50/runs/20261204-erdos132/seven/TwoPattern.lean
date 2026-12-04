import FiveColors
import GramConnector

namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/-- The long edges constitute one of the three perfect matchings on the
numbered four sites. The six arguments are ordered 01,02,03,12,13,23. -/
def longMatching (a b c d e f : Bool) : Prop :=
  (a = true ∧ f = true ∧ b = false ∧ c = false ∧ d = false ∧ e = false) ∨
  (b = true ∧ e = true ∧ a = false ∧ c = false ∧ d = false ∧ f = false) ∨
  (c = true ∧ d = true ∧ a = false ∧ b = false ∧ e = false ∧ f = false)

/-- Among all 64 assignments of squared lengths 1 and 2, exactly three
have zero planar Gram determinant. -/
theorem two_gram_iff_matching (a b c d e f : Bool) :
    gramPolynomial (weight a 2) (weight b 2) (weight c 2)
      (weight d 2) (weight e 2) (weight f 2) = 0 ↔ longMatching a b c d e f := by
  rw [shape_eq]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    norm_num [shape, factor, longMatching]

/-- The two long distances in a four-anchor configuration at ratio 2
are disjoint and cover the four anchors. The common scale may be arbitrary. -/
theorem two_anchor_long_matching (pts : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (pts i) (pts j) = s * weight (lab i j) 2) :
    longMatching (lab 0 1) (lab 0 2) (lab 0 3) (lab 1 2) (lab 1 3) (lab 2 3) := by
  apply (two_gram_iff_matching _ _ _ _ _ _).mp
  exact gram_at_scale pts (fun i j => weight (lab i j) 2) hs labels 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos132.Seven

#print axioms Erdos132.Seven.two_gram_iff_matching
#print axioms Erdos132.Seven.two_anchor_long_matching
