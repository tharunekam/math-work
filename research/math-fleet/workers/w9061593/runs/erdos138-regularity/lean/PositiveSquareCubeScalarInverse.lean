import SharpCubicWeylIntegerDensity
import TrueAmbientPowerAlternative

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

/-- A normalized positive-time power mean and its actual incomplete
sum differ by exactly the physical interval length. -/
theorem original_positive_power_mean_norm (s N : ℕ) (a : ℝ) :
    ‖originalPositivePowerMean s N a‖=
      ‖∑ n ∈ range N, recurPhase (((n:ℝ)+1)^s*a)‖/(N:ℝ) := by
  rw [originalPositivePowerMean,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),div_eq_mul_inv,mul_comm]

/-- The sharp inverse applies to the actual positive-time monomials
selected by the ambient filter in both degrees, with identical budgets. -/
theorem positive_square_cube_uniform_scalar_inverse (a : ℝ) (s D N : ℕ)
    (degree : s=2 ∨ s=3) (dp : 0<D) (size : 2^60*D^20≤N)
    (signal : (D:ℝ)⁻¹≤‖originalPositivePowerMean s N a‖) :
    ∃ q : ℕ, ∃ z : ℤ, 0<q ∧ q≤2^32*D^10 ∧
      (N:ℝ)^s*|(q:ℝ)*a-(z:ℝ)|≤(2:ℝ)^89*(D:ℝ)^32 := by
  let x : ℝ := D
  have xp : 0<x := by exact_mod_cast dp
  have x1 : 1≤x := by exact_mod_cast dp
  have base : (2:ℝ)^60*x^20≤(N:ℝ) := by exact_mod_cast size
  have np : 0<(N:ℝ) := lt_of_lt_of_le (by positivity) base
  rw [original_positive_power_mean_norm,le_div_iff₀ np] at signal
  rcases degree with rfl | rfl
  · have quad (n : ℕ) : recurPhase (((n:ℝ)+1)^2*a)=originalQuadraticWeyl a (2*a) a n := by
      unfold originalQuadraticWeyl
      congr 1
      ring
    simp_rw [quad] at signal
    have small : x⁻¹≤1 := by
      rw [inv_eq_one_div]
      exact (div_le_one xp).mpr x1
    have size6 : (2:ℝ)^19*x^6≤N := calc
      _ ≤ (2:ℝ)^60*x^20 := mul_le_mul (by norm_num)
        (pow_le_pow_right₀ x1 (by decide : 6≤20)) (by positivity) (by positivity)
      _ ≤ _ := base
    have ready : (2:ℝ)^19≤(x⁻¹)^6*N := by
      rw [inv_pow,inv_eq_one_div,one_div_mul_eq_div,le_div_iff₀ (by positivity : 0<x^6)]
      exact size6
    obtain ⟨q,z,qp,short,accurate⟩ := sharp_quadratic_weyl_via_original_hits
      a (2*a) a x⁻¹ N (inv_pos.mpr xp) small ready signal
    have qc : (q:ℝ)≤80*x^2 := by
      rwa [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity : 0<x^2)] at short
    have ec : (N:ℝ)^2*|(q:ℝ)*a-(z:ℝ)|≤(2:ℝ)^23*x^8 := by
      have same : (x⁻¹)^8*(N:ℝ)^2*|(q:ℝ)*a-(z:ℝ)|=
          ((N:ℝ)^2*|(q:ℝ)*a-(z:ℝ)|)/x^8 := by rw [inv_pow,div_eq_mul_inv]; ring
      rwa [same,div_le_iff₀ (by positivity : 0<x^8)] at accurate
    have short' : (q:ℝ)≤(2:ℝ)^32*x^10 := qc.trans
      (mul_le_mul (by norm_num) (pow_le_pow_right₀ x1 (by decide : 2≤10))
        (by positivity) (by positivity))
    refine ⟨q,z,qp,by exact_mod_cast short',ec.trans ?_⟩
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ x1 (by decide : 8≤32))
      (by positivity) (by positivity)
  · have cube (n : ℕ) : recurPhase (((n:ℝ)+1)^3*a)=originalCubicWeyl a (3*a) (3*a) a n := by
      unfold originalCubicWeyl
      congr 1
      ring
    simp_rw [cube] at signal
    exact sharp_cubic_weyl_integer_density a (3*a) (3*a) a D N dp size
      (by simpa only [div_eq_mul_inv,mul_comm] using signal)

end E138Regularity.Higher
