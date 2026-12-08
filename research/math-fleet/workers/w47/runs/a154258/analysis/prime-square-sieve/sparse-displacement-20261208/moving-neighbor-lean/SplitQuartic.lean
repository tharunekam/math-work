import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace A154258.SplitQuartic

/-- Binet's formula, after clearing the nonzero denominators. The signs are
the parities of the moving index and its fixed signed displacement. -/
theorem cleared_quartic {R : Type*} [CommRing R] (s t e v : R)
    (he : e ^ 2 = 1) (hv : v ^ 2 = 1) :
    (s ^ 2 * t ^ 2 - e * v) ^ 2 - s ^ 2 * (t ^ 2 - e) ^ 2 =
      s ^ 2 * (s ^ 2 - 1) * t ^ 4 + 2 * e * (1 - v) * s ^ 2 * t ^ 2 +
        (1 - s ^ 2) := by
  linear_combination (v ^ 2 - s ^ 2) * he + hv

/-- The odd-displacement discriminant becomes a square after clearing s². -/
theorem odd_discriminant {R : Type*} [CommRing R] (s : R) :
    16 * s ^ 2 - 4 * (s ^ 2 - 1) * (1 - s ^ 2) =
      4 * (s ^ 2 + 1) ^ 2 := by
  ring

/-- A quadratic in x² has no common root with its formal derivative if its
constant term and quadratic discriminant are nonzero in odd characteristic. -/
theorem quartic_has_simple_roots {K : Type*} [Field K] (a b c x : K)
    (two : (2 : K) ≠ 0) (constant : c ≠ 0)
    (discriminant : b ^ 2 - 4 * a * c ≠ 0)
    (root : a * x ^ 4 + b * x ^ 2 + c = 0) :
    4 * a * x ^ 3 + 2 * b * x ≠ 0 := by
  intro derivative
  have hx : x ≠ 0 := by
    intro hz
    apply constant
    simpa only [hz, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using root
  have factor : (2 * x) * (2 * a * x ^ 2 + b) = 0 := by
    calc
      _ = 4 * a * x ^ 3 + 2 * b * x := by ring
      _ = 0 := derivative
  have tangent : 2 * a * x ^ 2 + b = 0 :=
    (mul_eq_zero.mp factor).resolve_left (mul_ne_zero two hx)
  apply discriminant
  calc
    _ = (2 * a * x ^ 2 + b) ^ 2 - 4 * a * (a * x ^ 4 + b * x ^ 2 + c) := by ring
    _ = 0 := by rw [tangent, root]; ring

#print axioms cleared_quartic
#print axioms odd_discriminant
#print axioms quartic_has_simple_roots

end A154258.SplitQuartic
