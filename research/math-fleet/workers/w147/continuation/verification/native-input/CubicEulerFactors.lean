module

public import Mathlib.Tactic.Ring

public section

namespace BSDResearch.CubicBaseChange

variable {R : Type*} [CommRing R]

/-- Good-reduction characteristic polynomial in the local Euler variable. -/
def goodFactor (a q t : R) : R := 1 - a * t + q * t ^ 2

theorem goodFactor_from_roots (u v t : R) :
    goodFactor (u + v) (u * v) t = (1 - u * t) * (1 - v * t) := by
  unfold goodFactor
  ring

/-- At any given Frobenius eigenvalue the involution acting on the cubic
standard representation has eigenvalues +1 and -1. -/
theorem degree_two_factor (a q t : R) :
    goodFactor a q t * goodFactor a q (-t) =
      goodFactor (a ^ 2 - 2 * q) (q ^ 2) (t ^ 2) := by
  unfold goodFactor
  ring

/-- An inert prime contributes one residue-degree-three Euler factor.
Removing the original rational factor gives the standard twist's quartic. -/
theorem degree_three_factor (a q t : R) :
    goodFactor (a ^ 3 - 3 * q * a) (q ^ 3) (t ^ 3) =
      goodFactor a q t *
        (1 + a * t + (a ^ 2 - q) * t ^ 2 + a * q * t ^ 3 + q ^ 2 * t ^ 4) := by
  unfold goodFactor
  ring

/-- The quartic from an inert prime equals the pair of quadratic twists
at a nontrivial third root of unity, without adjoining a root on the left. -/
theorem third_root_twist (a q t w : R) (hw : w ^ 2 + w + 1 = 0) :
    goodFactor a q (w * t) * goodFactor a q (w ^ 2 * t) =
      1 + a * t + (a ^ 2 - q) * t ^ 2 + a * q * t ^ 3 + q ^ 2 * t ^ 4 := by
  have hw2 : w ^ 2 = -w - 1 := by
    calc
      w ^ 2 = (w ^ 2 + w + 1) - w - 1 := by ring
      _ = -w - 1 := by rw [hw]; ring
  have oneF : goodFactor a q (w * t) = 1 - a * w * t + q * (-w - 1) * t ^ 2 := by
    unfold goodFactor
    rw [mul_pow, hw2]
    ring
  have twoF : goodFactor a q (w ^ 2 * t) = 1 - a * (-w - 1) * t + q * w * t ^ 2 := by
    have hw4 : (w ^ 2) ^ 2 = w := by
      calc
        (w ^ 2) ^ 2 = (-w - 1) ^ 2 := by rw [hw2]
        _ = w ^ 2 + 2 * w + 1 := by ring
        _ = w := by rw [hw2]; ring
    unfold goodFactor
    rw [mul_pow, hw4, hw2]
    ring
  rw [oneF, twoF]
  calc
    _ = (1 + a * t + (a ^ 2 - q) * t ^ 2 + a * q * t ^ 3 + q ^ 2 * t ^ 4) -
        (a * t + q * t ^ 2) ^ 2 * (w ^ 2 + w + 1) := by ring
    _ = _ := by rw [hw, mul_zero, sub_zero]

end BSDResearch.CubicBaseChange

#print axioms BSDResearch.CubicBaseChange.goodFactor_from_roots
#print axioms BSDResearch.CubicBaseChange.degree_two_factor
#print axioms BSDResearch.CubicBaseChange.degree_three_factor
#print axioms BSDResearch.CubicBaseChange.third_root_twist

