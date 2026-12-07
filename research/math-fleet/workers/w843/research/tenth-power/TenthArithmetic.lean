import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Local arithmetic for a tenth-power Jacobsthal bound. The hypotheses on
the block moments and the modulus appear explicitly in these lemmas. -/

namespace Fleet687.Bonferroni

open Real

/-- The Chebyshev shell bound at each of the three outer block scales. -/
theorem large_shell_constant (a : ℕ) (large : 128 ≤ a) :
    Real.log 4 * (Real.log 2 + 1 / Real.log ((2 : ℝ)^a)) ≤ 49/50 := by
  have ap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have al : (128 : ℝ) ≤ a := by exact_mod_cast large
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lup : Real.log 2 ≤ (694:ℝ)/1000 := by linarith [Real.log_two_lt_d9]
  have sq : (Real.log 2)^2 ≤ ((694:ℝ)/1000)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lup) (add_nonneg lpos.le (by norm_num : 0 ≤ (694:ℝ)/1000))]
  have inv : (2:ℝ)/(a:ℝ) ≤ 2/128 := by
    apply (div_le_div_iff₀ ap (by norm_num : (0:ℝ)<128)).mpr
    linarith
  have lfour : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ)^2) := congrArg Real.log (by norm_num)
      _ = 2 * Real.log 2 := by simpa only [Nat.cast_ofNat] using (Real.log_pow (2 : ℝ) 2)
  rw [lfour, Real.log_pow]
  have rewrite : 2 * Real.log 2 * (Real.log 2 + 1 / ((a:ℝ) * Real.log 2)) =
      2 * (Real.log 2)^2 + 2/(a:ℝ) := by field_simp [lpos.ne', ap.ne'] <;> ring
  rw [rewrite]
  nlinarith

/-- Using the second elementary symmetric moment avoids an exponential density loss. -/
theorem large_shell_upper_two {S S₂ U : ℝ}
    (mass : S ≤ 49/50) (squares : S₂ ≤ S/100)
    (moment : U = 1-S+(S^2-S₂)/2) : 99/200 ≤ U := by
  have decrease : 0 ≤ ((49:ℝ)/50-S) * ((201:ℝ)/200-(S+49/50)/2) :=
    mul_nonneg (sub_nonneg.mpr mass) (by linarith)
  nlinarith

theorem large_shell_rank_two_error {S E U : ℝ}
    (zero : 0 ≤ S) (mass : S ≤ 49/50) (rank : E ≤ S^3/6)
    (upper : 99/200 ≤ U) :
    E/U ≤ ((49:ℝ)/50)^3 / (6*(99/200)) := by
  have pos : 0 < U := by linarith
  apply (div_le_iff₀ pos).mpr
  have cube : S^3 ≤ ((49:ℝ)/50)^3 := pow_le_pow_left₀ zero mass 3
  calc
    E ≤ S^3/6 := rank
    _ ≤ ((49:ℝ)/50)^3/6 := by linarith
    _ = (((49:ℝ)/50)^3 / (6*(99/200))) * (99/200) := by norm_num
    _ ≤ (((49:ℝ)/50)^3 / (6*(99/200))) * U :=
      mul_le_mul_of_nonneg_left upper (by norm_num)

/-- The three rank-two errors and the rank-six and higher tail leave more than one hundredth. -/
theorem tenth_power_error_budget :
    3 * (((49:ℝ)/50)^3 / (6*(99/200))) + 486/(256*53) < 99/100 := by norm_num

theorem tenth_power_window_margin {x q D : ℝ} (large : 1 ≤ x) (qpos : 0 ≤ q)
    (density : 1 ≤ 4*x*q^2) (modulus : D^6 ≤ 2^32*x^56) :
    D < (2^14*x^10)*q/100 := by
  have xpos : 0 < x := by linarith
  have hp : 1 ≤ (4*x*q^2)^3 := by
    calc (1:ℝ) = 1^3 := by norm_num
         _ ≤ (4*x*q^2)^3 := pow_le_pow_left₀ (by norm_num) density 3
  have h56 : 0 < x^56 := pow_pos xpos _
  have h57 : x^56 ≤ x^57 := by
    calc x^56 = x^56*1 := (mul_one _).symm
         _ ≤ x^56*x := mul_le_mul_of_nonneg_left large h56.le
         _ = x^57 := by ring
  have multiply := mul_le_mul_of_nonneg_left hp (show 0 ≤ x^57 from by positivity)
  have strict : D^6 < ((2^14*x^10)*q/100)^6 := by
    nlinarith only [modulus, h56, h57, multiply]
  by_contra! weak
  have pos : 0 ≤ (2^14*x^10)*q/100 := by positivity
  exact (not_lt_of_ge (pow_le_pow_left₀ pos weak 6)) strict

#print axioms large_shell_constant
#print axioms large_shell_upper_two
#print axioms large_shell_rank_two_error
#print axioms tenth_power_error_budget
#print axioms tenth_power_window_margin

end Fleet687.Bonferroni
