import Mathlib.Tactic.Ring

/-!
# Exact centered-polynomial certificate for the Erdős 677 search

This file proves an algebraic reduction used by our counterexample generator.
It is not a proof of Erdős 677, nor does it assert an LCM collision exists.
-/

namespace JSP550Search

def productFive (n : ℤ) : ℤ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

theorem productFive_centered (n : ℤ) :
    productFive n = (n + 3) * ((n + 3) ^ 2 - 1) * ((n + 3) ^ 2 - 4) := by
  unfold productFive
  ring

def scalePolynomial (a b p q z : ℤ) : ℤ :=
  (a * p ^ 5 - b * q ^ 5) * z ^ 2 -
    5 * (a * p ^ 3 - b * q ^ 3) * z + 4 * (a * p - b * q)

theorem scaled_product_identity (a b p q d : ℤ) :
    a * productFive (d * p - 3) - b * productFive (d * q - 3) =
      d * scalePolynomial a b p q (d ^ 2) := by
  unfold productFive scalePolynomial
  ring

/-- Every nonzero integral scale is covered by the quadratic in `d²`.
No size bound, approximation, or floating-point premise is used. -/
theorem scaled_product_eq_iff (a b p q d : ℤ) (hd : d ≠ 0) :
    a * productFive (d * p - 3) = b * productFive (d * q - 3) ↔
      scalePolynomial a b p q (d ^ 2) = 0 := by
  rw [← sub_eq_zero, scaled_product_identity, mul_eq_zero]
  simp only [hd, false_or]

/-- An integral root of the quadratic gives the exact square discriminant.
This is a necessary condition even when the leading coefficient vanishes. -/
theorem discriminant_square_of_scale {a b p q z : ℤ}
    (h : scalePolynomial a b p q z = 0) :
    (5 * (a * p ^ 3 - b * q ^ 3)) ^ 2 -
      16 * (a * p ^ 5 - b * q ^ 5) * (a * p - b * q) =
    (2 * (a * p ^ 5 - b * q ^ 5) * z -
      5 * (a * p ^ 3 - b * q ^ 3)) ^ 2 := by
  have hid :
      (2 * (a * p ^ 5 - b * q ^ 5) * z -
        5 * (a * p ^ 3 - b * q ^ 3)) ^ 2 =
      (5 * (a * p ^ 3 - b * q ^ 3)) ^ 2 -
        16 * (a * p ^ 5 - b * q ^ 5) * (a * p - b * q) +
        4 * (a * p ^ 5 - b * q ^ 5) * scalePolynomial a b p q z := by
    unfold scalePolynomial
    ring
  rw [h, mul_zero, add_zero] at hid
  exact hid.symm

#print axioms productFive_centered
#print axioms scaled_product_eq_iff
#print axioms discriminant_square_of_scale

end JSP550Search
