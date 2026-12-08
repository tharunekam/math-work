import TrimAllTrueOriginalGeneratorAxes

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalGeneratorCoefficient (Γ : ℝ) : ℝ :=
  (Γ/2)^1062/(6*(2:ℝ)^290)

def originalGeneratorDepth : ℕ → ℕ
  | 0 => 0
  | n+1 => originalGeneratorDepth n*1063+1

theorem original_generator_trim_power (Γ x : ℝ) :
    originalGeneratorTrim Γ x=originalGeneratorCoefficient Γ*x^1063 := by
  unfold originalGeneratorTrim originalGeneratorCoefficient
  rw [show Γ*(x/2)=(Γ/2)*x by ring,mul_pow]
  ring

/-- The ambient field size disappears from the true generator density
after normalizing the input. At fixed dimension this is a single explicit
power of the original mass times a power of the spectral coefficient. -/
theorem true_generator_density_power (Γ x : ℝ) (n : ℕ) :
    trueGeneratorMass Γ x n=originalGeneratorCoefficient Γ^(originalGeneratorDepth n)*x^(1063^n) := by
  induction n with
  | zero => simp [trueGeneratorMass,originalGeneratorDepth]
  | succ n ih =>
    rw [trueGeneratorMass,original_generator_trim_power,ih,mul_pow,←pow_mul,←pow_mul,
      originalGeneratorDepth,pow_succ 1063 n,pow_succ]
    ring

theorem true_generator_density_mono {Γ Γ' a b : ℝ} (gp : 0<Γ) (ap : 0<a)
    (g : Γ≤Γ') (scale : a≤b) (n : ℕ) : trueGeneratorMass Γ a n ≤ trueGeneratorMass Γ' b n := by
  induction n with
  | zero => exact scale
  | succ n ih =>
    let x := trueGeneratorMass Γ a n
    let y := trueGeneratorMass Γ' b n
    have xp : 0<x := true_generator_mass_pos gp ap _
    have yp : 0<y := true_generator_mass_pos (gp.trans_le g) (ap.trans_le scale) _
    have half : x/2 ≤ y/2 := div_le_div_of_nonneg_right ih (by norm_num)
    have product : Γ*(x/2) ≤ Γ'*(y/2) := mul_le_mul g half (by positivity) (gp.le.trans g)
    change x/2*((Γ*(x/2))^1062/(3*(2:ℝ)^290)) ≤ y/2*((Γ'*(y/2))^1062/(3*(2:ℝ)^290))
    exact mul_le_mul half (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) product 1062)
      (by positivity)) (by positivity) (by positivity)

end E138Regularity.PhysicalProbeSampling
