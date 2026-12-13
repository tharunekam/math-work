import Mathlib

namespace Fleet661

theorem twoBand_complex_slope_expand {F : Type*} [CommRing F]
    (X Y N T Tc l lc m mc : F) :
    Y - m * Tc - mc * T + m * mc * X - (l - m) * (lc - mc) * N =
      (X - N) * m * mc + (lc * N - Tc) * m + (l * N - T) * mc +
        Y - l * lc * N := by
  ring

theorem twoBand_positive_difference_product (a b c d : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hsub : a - b = c - d)
    (hmul : a * b = c * d) : a = c ∧ b = d := by
  have hz : (a - c) * (a + d) = 0 := by
    linear_combination hmul + a * hsub
  have hpos : 0 < a + d := add_pos ha hd
  have he : a = c := sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hpos))
  exact ⟨he, by linarith⟩

theorem twoBand_extraction_threshold (n k : ℝ) (h : 20*k < n) :
    4*k < (n-12*k)/2 := by linarith

theorem twoBand_extraction_mass (n k b : ℝ) (h : (n-4*k)/2 ≤ b) :
    (n-12*k)/2 ≤ b-4*k := by linarith

end Fleet661
