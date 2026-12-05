/-
Parts of the real-place calculation and the local minimal-discriminant comparison
are adapted from the Tau Ceti contributors, copyright 2026, Apache License 2.0.
TauCetiProject/TauCeti at 4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc,
RealPeriod/Basic.lean and MinimalModel/Basic.lean. The target here is the exact
registered number-field period, with both archimedean measures and adic completions.
-/
import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture
import BSDResearch.ComplexPeriodScaling

namespace BSDResearch.PeriodNormalization

open MeasureTheory WeierstrassCurve Polynomial NumberField IsDedekindDomain
open scoped Classical
noncomputable section

private theorem real_polynomial (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) (x : ℝ) :
    (C • W).Ψ₂Sq.eval x = ((C.u⁻¹ : ℝˣ) : ℝ) ^ 6 * W.Ψ₂Sq.eval ((C.u : ℝ) ^ 2 * x + C.r) := by
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, ← inv_pow, Units.val_pow_eq_pow_val]
  ring

theorem real_period_variableChange (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) :
    (2 * ∫ x : ℝ, (Real.sqrt ((C • W).Ψ₂Sq.eval x))⁻¹) =
    |(C.u : ℝ)| * (2 * ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹) := by
  let f : ℝ → ℝ := fun x ↦ (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  have hu : 0 < |(C.u : ℝ)| := abs_pos.mpr C.u.ne_zero
  have h6 : ((C.u⁻¹ : ℝˣ) : ℝ) ^ 6 = ((|(C.u : ℝ)| ^ 3)⁻¹) ^ 2 := by
    have habs : |(C.u : ℝ)| ^ 6 = (C.u : ℝ) ^ 6 := (by decide : Even 6).pow_abs _
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_pow, ← pow_mul, habs]
  have hpt (x : ℝ) : (Real.sqrt ((C • W).Ψ₂Sq.eval x))⁻¹ =
      |(C.u : ℝ)| ^ 3 * f ((C.u : ℝ) ^ 2 * x + C.r) := by
    simp only [real_polynomial, h6, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      mul_inv, inv_inv, f]
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y ↦ f (y + C.r)) ((C.u : ℝ) ^ 2),
    integral_add_right_eq_self, smul_eq_mul, abs_inv, abs_pow]
  change 2 * (|(C.u : ℝ)| ^ 3 * ((|(C.u : ℝ)| ^ 2)⁻¹ * ∫ x : ℝ, f x)) =
    |(C.u : ℝ)| * (2 * ∫ x : ℝ, f x)
  field_simp [hu.ne'] <;> ring

section LocalMinimal

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

private theorem minimal_val_le {W W' : WeierstrassCurve F} [hm : IsMinimal R W]
    [IsIntegral R W'] (D : VariableChange F) (hD : D • W = W') :
    valuation F (maximalIdeal R) W'.Δ ≤ valuation F (maximalIdeal R) W.Δ := by
  have hint : IsIntegral R (D • W) := by rw [hD]; infer_instance
  have h : valuation_Δ_aux R (D • W) ≤ valuation_Δ_aux R ((1 : VariableChange F) • W) :=
    (le_total (valuation_Δ_aux R ((1 : VariableChange F) • W)) (valuation_Δ_aux R (D • W))).elim
      (hm.val_Δ_maximal.2 hint) id
  rw [hD, one_smul] at h
  rw [← valuation_Δ_aux_eq_of_isIntegral R W', ← valuation_Δ_aux_eq_of_isIntegral R W,
    Subtype.coe_le_coe]
  exact h

theorem minimal_discriminant_valuation_variableChange (W : WeierstrassCurve F) (C : VariableChange F) :
    valuation F (maximalIdeal R) ((C • W).minimal R).Δ =
      valuation F (maximalIdeal R) (W.minimal R).Δ := by
  let D := (W.exists_isMinimal R).choose
  let D' := ((C • W).exists_isMinimal R).choose
  have heq : (D' * C * D⁻¹) • W.minimal R = (C • W).minimal R := by
    change (D' * C * D⁻¹) • (D • W) = D' • (C • W)
    rw [mul_smul, mul_smul, inv_smul_smul]
  exact le_antisymm (minimal_val_le R _ heq)
    (minimal_val_le R (D' * C * D⁻¹)⁻¹ (by rw [← heq, inv_smul_smul]))

end LocalMinimal

variable {K : Type*} [Field K] [NumberField K]

private def minDisc (E : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    let V := v.adicCompletion K
    let R := v.adicCompletionIntegers K
    let d := ((E⁄V).minimal R).Δ
    v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation V d)).toNat

private theorem minDisc_change (E : WeierstrassCurve K) (C : VariableChange K) :
    minDisc (C • E) = minDisc E := by
  apply finprod_congr
  intro v
  let V := v.adicCompletion K
  let R := v.adicCompletionIntegers K
  change v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal R).valuation V
    (((C • E).map (algebraMap K V)).minimal R).Δ)).toNat = _
  rw [← WeierstrassCurve.map_variableChange, minimal_discriminant_valuation_variableChange]

private def localArch (E : WeierstrassCurve K) (v : InfinitePlace K) : ℝ :=
  if h : v.IsReal then
    let W := E.map (InfinitePlace.embedding_of_isReal h)
    2 * ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  else
    let W := E.map v.embedding
    4 * ∫ z : ℂ, ‖W.Ψ₂Sq.eval z‖⁻¹

private theorem localArch_change (E : WeierstrassCurve K) (C : VariableChange K) (v : InfinitePlace K) :
    localArch (C • E) v = v (C.u : K) ^ v.mult * localArch E v := by
  by_cases h : v.IsReal
  · have hu : |((C.map (InfinitePlace.embedding_of_isReal h)).u : ℝ)| = v (C.u : K) := by
      simpa only [Real.norm_eq_abs] using InfinitePlace.norm_embedding_of_isReal h (C.u : K)
    simp only [localArch, dif_pos h, ← WeierstrassCurve.map_variableChange,
      real_period_variableChange, hu, InfinitePlace.mult, if_pos h, pow_one]
  · have hu : ‖((C.map v.embedding).u : ℂ)‖ = v (C.u : K) :=
      v.norm_embedding_eq (C.u : K)
    simp only [localArch, dif_neg h, ← WeierstrassCurve.map_variableChange,
      BSDResearch.ComplexPeriod.complex_period_variableChange, hu, InfinitePlace.mult, if_neg h]

private theorem correction_rescale {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    (d⁻¹ ^ 12 * a / b) ^ (1 / 12 : ℝ) = d⁻¹ * (a / b) ^ (1 / 12 : ℝ) := by
  rw [mul_div_assoc, Real.mul_rpow (by positivity) (div_nonneg ha hb), one_div]
  congr 1
  exact Real.pow_rpow_inv_natCast (inv_nonneg.mpr hd.le) (by decide : (12 : ℕ) ≠ 0)

/-- A change of Weierstrass coordinates preserves the entire period in the
registered strong BSD formula, including its adic minimal-discriminant correction. -/
theorem registered_period_variableChange (E : WeierstrassCurve K) (C : VariableChange K) :
    OMA.S_wp_birch_and_swinnerton_dyer_conjecture.period (C • E) =
      OMA.S_wp_birch_and_swinnerton_dyer_conjecture.period E := by
  let u := (C.u : K)
  let d : ℝ := |(Algebra.norm ℚ u : ℝ)|
  have hnu : Algebra.norm ℚ u ≠ 0 := Algebra.norm_ne_zero_iff.mpr C.u.ne_zero
  have hd : 0 < d := abs_pos.mpr (by exact_mod_cast hnu)
  have hdelta : |(Algebra.norm ℚ (C • E).Δ : ℝ)| = d⁻¹ ^ 12 * |(Algebra.norm ℚ E.Δ : ℝ)| := by
    simp [d, u, variableChange_Δ, Units.val_inv_eq_inv_val, abs_mul, abs_pow, abs_inv]
  have harch : (∏ v : InfinitePlace K, localArch (C • E) v) = d * ∏ v : InfinitePlace K, localArch E v := by
    simp_rw [localArch_change]
    rw [Finset.prod_mul_distrib]
    congr 1
    simpa only [d, u, Rat.cast_abs] using InfinitePlace.prod_eq_abs_norm (C.u : K)
  change (|(Algebra.norm ℚ (C • E).Δ : ℝ)| / (minDisc (C • E)).absNorm) ^ (1 / 12 : ℝ) *
    (∏ v : InfinitePlace K, localArch (C • E) v) =
    (|(Algebra.norm ℚ E.Δ : ℝ)| / (minDisc E).absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : InfinitePlace K, localArch E v
  rw [hdelta, minDisc_change, correction_rescale (abs_nonneg _) (Nat.cast_nonneg _) hd, harch]
  field_simp [hd.ne'] <;> ring

end
end BSDResearch.PeriodNormalization

#print axioms BSDResearch.PeriodNormalization.real_period_variableChange
#print axioms BSDResearch.PeriodNormalization.minimal_discriminant_valuation_variableChange
#print axioms BSDResearch.PeriodNormalization.registered_period_variableChange
