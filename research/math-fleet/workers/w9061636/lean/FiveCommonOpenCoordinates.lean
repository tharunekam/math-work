import Mathlib

namespace BealCM.FiveFibre.CommonOpenCoordinates

variable {K : Type*} [Field K]

/-- The inversion exchanging the old and reciprocal pointed charts is
regular on the ordinate-inverted open curve. -/
theorem inversion_preserves_curve (x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x ^ 5 - x) :
    (y / x ^ 3) ^ 2 = (-1 / x) ^ 5 - (-1 / x) := by
  field_simp
  linear_combination h

/-- The square of this inversion is the hyperelliptic involution. -/
theorem inversion_square (x y : K) (hx : x ≠ 0) :
    -1 / (-1 / x) = x ∧ (y / x ^ 3) / (-1 / x) ^ 3 = -y := by
  constructor <;> field_simp <;> ring

/-- The forward wild map in reciprocal coordinates preserves the same
quintic over the residue field of characteristic five. -/
theorem wild_preserves_curve [CharP K 5] (x y : K) (hd : 1 + x ≠ 0)
    (h : y ^ 2 = x ^ 5 - x) :
    (y / (1 + x) ^ 3) ^ 2 = (x / (1 + x)) ^ 5 - x / (1 + x) := by
  have h5 : (5 : K) = 0 := CharP.cast_eq_zero K 5
  field_simp
  linear_combination h + (x ^ 2 + 2 * x ^ 3 + 2 * x ^ 4 + x ^ 5) * h5

/-- Conjugation of the wild coordinate map by inversion gives the
standard translation used by the geometric class-group norm. -/
theorem wild_conjugation (x y : K) (hx : x ≠ 0) (hd : x - 1 ≠ 0) :
    (-1 / x) / (1 + (-1 / x)) = -1 / (x - 1) ∧
    (y / x ^ 3) / (1 + (-1 / x)) ^ 3 = y / (x - 1) ^ 3 := by
  have hc : 1 + (-1 / x) = (x - 1) / x := by
    field_simp
    ring
  rw [hc]
  constructor <;> field_simp <;> ring

/-- The reflected ordinate multiplier changes sign between the pointed
charts because the coordinate inversion has odd denominator degree. -/
theorem tame_conjugation (i x y : K) (hx : x ≠ 0) :
    -(-1 / x) = -1 / (-x) ∧
    i * (y / x ^ 3) = ((-i) * y) / (-x) ^ 3 := by
  constructor <;> field_simp <;> ring

#print axioms inversion_preserves_curve
#print axioms inversion_square
#print axioms wild_preserves_curve
#print axioms wild_conjugation
#print axioms tame_conjugation
end BealCM.FiveFibre.CommonOpenCoordinates
