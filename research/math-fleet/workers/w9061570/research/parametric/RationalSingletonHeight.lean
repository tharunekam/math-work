import Mathlib.Tactic

namespace OeisA67599Research

private theorem one_le_int_abs {a : ℤ} (ha : a ≠ 0) : 1 ≤ |a| := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_neg (by omega : a < 0)]
    omega

/-- If the positive fixed prefix is P, the earlier rational constants have
numerator product A and denominator product B, and the final constant is Z/D,
the constant term of the decimal equation bounds the prefix by its denominators. -/
theorem terminal_rational_denominator_height {P A B Z D : ℤ}
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hD : 0 ≤ D) (hA : A ≠ 0) (hZ : Z ≠ 0)
    (heq : P * A * Z = (10 * Z + D) * B) :
    P ≤ (10 + D) * B := by
  have ha := one_le_int_abs hA
  have hz := one_le_int_abs hZ
  have he := congrArg (fun z : ℤ => |z|) heq
  change |P * A * Z| = |(10 * Z + D) * B| at he
  simp only [abs_mul, abs_of_nonneg hP, abs_of_nonneg hB] at he
  have ht : |10 * Z + D| ≤ 10 * |Z| + D := by
    simpa only [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 10), abs_of_nonneg hD]
      using (abs_add_le (10 * Z) D)
  have hl : P ≤ P * |A| := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left ha hP)
  have hp : P * |Z| ≤ (10 * |Z| + D) * B := calc
    P * |Z| ≤ P * |A| * |Z| := mul_le_mul_of_nonneg_right hl (abs_nonneg Z)
    _ = |10 * Z + D| * B := he
    _ ≤ (10 * |Z| + D) * B := mul_le_mul_of_nonneg_right ht hB
  have hsurplus := mul_nonneg (mul_nonneg hD hB) (sub_nonneg.mpr hz)
  by_contra hbad
  have hstrict : 0 < (P - (10 + D) * B) * |Z| :=
    mul_pos (by omega) (by omega)
  nlinarith only [hp, hsurplus, hstrict]

/-- Preserving the reduced last denominator D turns the height bound into a
bound on the product of all denominator entries. -/
theorem terminal_rational_denominator_product {P B D : ℤ}
    (hB : 0 ≤ B) (hD : 1 ≤ D) (h : P ≤ (10 + D) * B) :
    P ≤ 11 * (D * B) := by
  have hmul := mul_le_mul_of_nonneg_right (show 10 + D ≤ 11 * D by omega) hB
  nlinarith only [h, hmul]

/-- The size of the positive decimal leading contribution rules out a fixed
prefix whenever the final denominator is at most ten and the earlier
denominators have product at most ten to the number of earlier singletons. -/
theorem terminal_small_constant_denominators {P B D T C : ℤ}
    (hT : 0 < T) (hC : 2 ≤ C) (hB : 0 ≤ B) (hprod : B ≤ T)
    (hD : D ≤ 10) (hheight : P ≤ (10 + D) * B)
    (hlead : 10 * T * C < P) : False := by
  have hupper := mul_le_mul_of_nonneg_right (show 10 + D ≤ 20 by omega) hB
  have hlower := mul_le_mul_of_nonneg_left hC (show 0 ≤ 10 * T by omega)
  nlinarith only [hheight, hupper, hprod, hlead, hlower]

end OeisA67599Research
