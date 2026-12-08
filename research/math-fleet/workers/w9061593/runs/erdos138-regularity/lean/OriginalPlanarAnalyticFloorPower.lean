import ExplicitOriginalPlanarHost
import NaturalPolynomialBounds

namespace E138Regularity.PhysicalProbeSampling
open E138Regularity.Higher

/-- The real logarithm/exponential bound used by the original Bohr
partition grows only polynomially in the requested side. Its natural
exponent is the ceiling of 64 times the actual accumulated rank. -/
theorem original_planar_analytic_floor_power (R ρ : ℝ) (rp : 0<R) (w : ℕ) :
    let k := ⌈64*R⌉₊
    originalPlanarAnalyticFloor R ρ w ≤
      max ⌈Real.exp (64*R*Real.log (64/ρ))⌉₊ (2^k)*(w+1)^k := by
  intro k
  let x : ℝ := 2*((w:ℝ)+1)
  let A := 64*R*Real.log (64/ρ)
  let C := max ⌈Real.exp A⌉₊ (2^k)
  have xp : 1≤x := by dsimp only [x]; linarith only [Nat.cast_nonneg (R:=ℝ) w]
  have xpositive : 0<x := zero_lt_one.trans_le xp
  have logMono : Real.log (2*(w:ℝ))≤Real.log x := by
    by_cases z : w=0
    · subst w
      simpa only [Nat.cast_zero,mul_zero,Real.log_zero] using Real.log_nonneg xp
    · apply Real.log_le_log (by exact mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)))
      dsimp only [x]
      linarith
  have ex : 64*R≤(k:ℝ) := Nat.le_ceil _
  have top : 64*R*Real.log (2*(w:ℝ))≤(k:ℝ)*Real.log x :=
    (mul_le_mul_of_nonneg_left logMono (by positivity)).trans
      (mul_le_mul_of_nonneg_right ex (Real.log_nonneg xp))
  have limit : Real.exp (64*R*Real.log (2*(w:ℝ)))≤x^k := by
    rw [←Real.exp_log (pow_pos xpositive k),Real.log_pow]
    exact Real.exp_le_exp.mpr top
  have num : x^k=(((2^k)*(w+1)^k:ℕ):ℝ) := by
    dsimp only [x]
    push_cast
    rw [mul_pow]
  have factor : 1≤(w+1)^k := Nat.one_le_pow _ _ (by omega)
  have base : ⌈Real.exp A⌉₊≤C*(w+1)^k :=
    (le_max_left _ _).trans ((by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C factor))
  have power : 2^k*(w+1)^k≤C*(w+1)^k := Nat.mul_le_mul_right _ (le_max_right _ _)
  change ⌈Real.exp (max A (64*R*Real.log (2*(w:ℝ))))⌉₊≤C*(w+1)^k
  apply Nat.ceil_le.mpr
  rcases le_total A (64*R*Real.log (2*(w:ℝ))) with small | large
  · rw [max_eq_right small]
    rw [num] at limit
    exact limit.trans (by exact_mod_cast power)
  · rw [max_eq_left large]
    exact (Nat.le_ceil _).trans (by exact_mod_cast base)

theorem polynomial_original_planar_analytic_floor (R ρ : ℝ) (rp : 0<R) :
    HasNaturalPolynomialBound (originalPlanarAnalyticFloor R ρ) :=
  ⟨_,⌈64*R⌉₊,fun w => original_planar_analytic_floor_power R ρ rp w⟩

end E138Regularity.PhysicalProbeSampling
