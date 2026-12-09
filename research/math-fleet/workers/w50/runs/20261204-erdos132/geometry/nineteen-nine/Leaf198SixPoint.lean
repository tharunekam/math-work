import Mathlib
import MixedGram

namespace Erdos132.Leaf198SixPoint

open Erdos132.PlanarGram Erdos132.MixedGram

/-- The six-pin squared-distance pattern, in inherited cyclic order. -/
def pattern (s : Fin 8 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![0, s 5, s 7, s 6, s 4, s 2],
    ![s 5, 0, s 1, s 6, s 7, s 6],
    ![s 7, s 1, 0, s 5, s 7, s 7],
    ![s 6, s 6, s 5, 0, s 2, s 3],
    ![s 4, s 7, s 7, s 2, 0, s 0],
    ![s 2, s 6, s 7, s 3, s 0, 0]]

private def gramPattern (s : Fin 8 → ℝ) (i j : Fin 6) : ℝ :=
  pattern s 0 i + pattern s 0 j - pattern s i j

private def minor (s : Fin 8 → ℝ) (rows cols : Fin 3 → Fin 6) : ℝ :=
  det3 (fun i j => gramPattern s (rows i) (cols j))

/-- A mixed-Gram identity for the six-point diameter pattern. -/
theorem gram_identity (p : Fin 6 → Plane) (s : Fin 8 → ℝ)
    (realization : ∀ i j, sqDist (p i) (p j) = pattern s i j) :
    2*(s 2-s 1)*(s 7-s 6)*(s 7-s 5) = 0 := by
  have zero_minor (rows cols : Fin 3 → Fin 6) : minor s rows cols = 0 := by
    have geometric := Erdos132.MixedGram.minor_zero (p 0)
      (fun i => p (rows i)) (fun j => p (cols j))
    simpa only [minor, gramPattern, entry, realization] using geometric
  have h0 := zero_minor ![1, 2, 3] ![1, 2, 3]
  have h1 := zero_minor ![1, 2, 4] ![1, 2, 3]
  have h2 := zero_minor ![1, 2, 4] ![1, 2, 4]
  have h3 := zero_minor ![1, 2, 5] ![1, 2, 5]
  have h4 := zero_minor ![1, 3, 4] ![1, 2, 3]
  have h5 := zero_minor ![1, 3, 4] ![1, 2, 4]
  have h6 := zero_minor ![1, 3, 4] ![1, 3, 4]
  have h7 := zero_minor ![2, 3, 4] ![1, 2, 3]
  have h8 := zero_minor ![2, 3, 4] ![1, 2, 4]
  have h9 := zero_minor ![2, 3, 4] ![1, 3, 4]
  have h10 := zero_minor ![2, 3, 4] ![2, 3, 4]
  norm_num [minor, gramPattern, pattern, det3] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linear_combination 1*h0 - 2*h1 + 1*h2 - 1*h3 + 2*h4 - 2*h5 + 1*h6 - 2*h7 + 2*h8 - 2*h9 + 1*h10

/-- Two strict shorter levels force the indicated remaining pair equality. -/
theorem forced_equality (p : Fin 6 → Plane) (s : Fin 8 → ℝ)
    (realization : ∀ i j, sqDist (p i) (p j) = pattern s i j)
    (upper_gap : s 6 < s 7) (upper_span : s 5 < s 7) : s 2 = s 1 := by
  have first := (mul_eq_zero.mp (gram_identity p s realization)).resolve_right
    (ne_of_gt (sub_pos.mpr upper_span))
  have second := (mul_eq_zero.mp first).resolve_right
    (ne_of_gt (sub_pos.mpr upper_gap))
  exact sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left (by norm_num))

/-- This six-point pattern contradicts the indicated strict distance order. -/
theorem impossible (p : Fin 6 → Plane) (s : Fin 8 → ℝ)
    (realization : ∀ i j, sqDist (p i) (p j) = pattern s i j)
    (lower_gap : s 1 < s 2) (upper_gap : s 6 < s 7)
    (upper_span : s 5 < s 7) : False := by
  exact (ne_of_gt lower_gap) (forced_equality p s realization upper_gap upper_span)

end Erdos132.Leaf198SixPoint

#print axioms Erdos132.Leaf198SixPoint.gram_identity
#print axioms Erdos132.Leaf198SixPoint.forced_equality
#print axioms Erdos132.Leaf198SixPoint.impossible
