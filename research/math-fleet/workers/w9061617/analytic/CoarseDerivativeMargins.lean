import Mathlib

/-!
The power comparisons needed for the finite derivative estimates, expressed
independently of the analytic bounds. In the fifth-derivative test put
M=(N^5/U)^(1/30) and take H₁,H₂,H₃ of sizes M²,M⁴,M⁸. The last inverse
curvature term costs M^15 before averaging and M^11 after averaging over H₃.
Three square roots turn it into N^(7/8) M^(11/8). Multiplying by P/√U and
substituting N=U/P gives the inner B remainder P^(-5/48) U^(67/120).
-/

namespace Fleet687.ClassicalPairs

theorem fifth_derivative_error {T P U : ℝ} (hT : 1 ≤ T)
    (hP : T^((89:ℝ)/205) ≤ P) (hU : 0 ≤ U) (upper : U ≤ T^((55:ℝ)/82)) :
    P^(-(5:ℝ)/48)*U^((67:ℝ)/120) ≤ T^((27:ℝ)/82) := by
  have tp : 0<T := by linarith
  have scale := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos tp ((89:ℝ)/205)) hP
    (show -(5:ℝ)/48 ≤ 0 by norm_num)
  have height := Real.rpow_le_rpow hU upper (show (0:ℝ) ≤ 67/120 by norm_num)
  calc
    _ ≤ (T^((89:ℝ)/205))^(-(5:ℝ)/48)*(T^((55:ℝ)/82))^((67:ℝ)/120) :=
      mul_le_mul scale height (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_mul tp.le,← Real.rpow_mul tp.le,← Real.rpow_add tp]; norm_num

theorem fourth_derivative_range {T P : ℝ} (hT : 1 ≤ T)
    (hP : 0 ≤ P) (upper : P ≤ T^((107:ℝ)/246)) :
    T^((1:ℝ)/14)*P^((3:ℝ)/14) ≤ T^((27:ℝ)/164) ∧
    T^(-(1:ℝ)/14)*P^((15:ℝ)/28) ≤ T^((27:ℝ)/164) := by
  have tp : 0<T := by linarith
  constructor
  · calc
      _ ≤ T^((1:ℝ)/14)*(T^((107:ℝ)/246))^((3:ℝ)/14) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP upper (by norm_num)) (by positivity)
      _ = _ := by rw [←Real.rpow_mul tp.le,←Real.rpow_add tp]; norm_num
  · calc
      _ ≤ T^(-(1:ℝ)/14)*(T^((107:ℝ)/246))^((15:ℝ)/28) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP upper (by norm_num)) (by positivity)
      _ = T^((27:ℝ)/164-1/328) := by rw [←Real.rpow_mul tp.le,←Real.rpow_add tp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem derivative_ranges_cover {T P : ℝ} (hT : 1 ≤ T) :
    P ≤ T^((107:ℝ)/246) ∨ T^((89:ℝ)/205) ≤ P := by
  have ht : T^((89:ℝ)/205) ≤ T^((107:ℝ)/246) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  rcases le_total P (T^((107:ℝ)/246)) with hl | hr
  · exact Or.inl hl
  · exact Or.inr (ht.trans hr)

theorem derivative_range_overlap : (107:ℝ)/246 - 89/205 = 1/1230 := by norm_num

#print axioms fifth_derivative_error
#print axioms fourth_derivative_range
end Fleet687.ClassicalPairs
