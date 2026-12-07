import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set

namespace W589

/-- The Jacobian and Hölder exponents leave an integrable singularity. -/
theorem scalar_weight_integrable :
    IntervalIntegrable (fun t : ℝ => t ^ (-(4/5 : ℝ))) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

/-- The exact unit-interval Taylor weight in the three-dimensional estimate. -/
theorem scalar_weight : (∫ t : ℝ in 0..1, t ^ (-(4/5 : ℝ))) = 5 := by
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(4/5:ℝ)))]
  norm_num [Real.zero_rpow]

theorem combine_weight {t : ℝ} (ht : 0 < t) :
    t * t ^ (-(9/5 : ℝ)) = t ^ (-(4/5 : ℝ)) := by
  calc
    _ = t ^ (1:ℝ) * t ^ (-(9/5:ℝ)) := by rw [Real.rpow_one]
    _ = t ^ ((1:ℝ) + -(9/5:ℝ)) := (Real.rpow_add ht _ _).symm
    _ = _ := by norm_num

/-- A ray average with homothetic loss t^(-9/5) costs at most 5K
after multiplication by the Taylor factor t. -/
theorem weight_le (g : ℝ → ℝ) (K : ℝ)
    (integrable : IntervalIntegrable (fun t => t*g t) volume 0 1)
    (envelope : ∀ t ∈ Ioc (0:ℝ) 1, g t ≤ t^(-(9/5:ℝ))*K) :
    (∫ t : ℝ in 0..1, t*g t) ≤ 5*K := by
  calc
    _ ≤ ∫ t : ℝ in 0..1, t^(-(4/5:ℝ))*K := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) integrable
        (scalar_weight_integrable.mul_const K)
      intro t ht
      calc
        t*g t ≤ t*(t^(-(9/5:ℝ))*K) :=
          mul_le_mul_of_nonneg_left (envelope t ⟨ht.1,le_of_lt ht.2⟩) (le_of_lt ht.1)
        _ = t^(-(4/5:ℝ))*K := by rw [← mul_assoc, combine_weight ht.1]
    _ = _ := by rw [intervalIntegral.integral_mul_const,scalar_weight]

end W589

#print axioms W589.scalar_weight
#print axioms W589.weight_le
