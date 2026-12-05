import Mathlib

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-!
# The real factor of the number-field BSD period

The real period, its whole-line nonnegative-integral expression, finiteness and
positivity are by the Tau Ceti contributors. This adaptation for mathlib
0df444a360eaa60ab8c11dca51a86af692955474 uses TauCetiProject/TauCeti commit
4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc, RealPeriod/Basic.lean blob
799976b1842c5dc143f501cd90eb1f8117143169. The scalar estimates are from
Analysis/SpecialFunctions/Pow/NNReal.lean (4da3fd990fd4a02d0d3c0afa15a36945319a0938)
and Pow/Real.lean (dab4a895a00e66ad9f0e4fa752e05e8c503e08b6).
The real-projection bound adapts MeasureTheory/Integral/NormRpow.lean
(0d2d0d3ea94525cc13d4fc660695c67a4883e293) using the pinned mathlib's local
integrability test. The last declarations connect the literal whole-line
Bochner integral and its integrability to the Tau Ceti period.
-/

open MeasureTheory Polynomial Set
open scoped ENNReal

namespace Real

theorem inv_sqrt_eq_rpow (x : ℝ) : (√x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -2⁻¹ by norm_num]
  rcases le_or_gt 0 x with hx | hx
  · rw [sqrt_eq_rpow, rpow_neg hx, one_div]
  · rw [sqrt_eq_zero'.mpr hx.le, inv_zero, rpow_def_of_neg hx, neg_mul, cos_neg, inv_mul_eq_div,
      cos_pi_div_two, mul_zero]

end Real

namespace ENNReal

theorem rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ z = -w := ⟨-z, neg_nonneg.mpr hz, (neg_neg z).symm⟩
  rw [rpow_neg, rpow_neg]
  exact ENNReal.inv_le_inv.mpr (rpow_le_rpow hxy hw)

theorem ofReal_inv_sqrt_le_enorm_rpow (x : ℝ) : ENNReal.ofReal (√x)⁻¹ ≤ ‖x‖ₑ ^ (-2⁻¹ : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · simp [Real.sqrt_eq_zero'.mpr hx]
  rw [Real.inv_sqrt_eq_rpow, ← ofReal_rpow_of_pos hx, Real.enorm_of_nonneg hx.le]
  norm_num

theorem ofReal_inv_sqrt_le_of_pow_three_le {d y : ℝ} (hy : 0 < y) (h : y ^ 3 ≤ 2 * |d|) :
    ENNReal.ofReal (√d)⁻¹ ≤ ENNReal.ofReal √2 * ENNReal.ofReal (y ^ (-(3 / 2 : ℝ))) := by
  rcases le_or_gt d 0 with hd | hd
  · simp [Real.sqrt_eq_zero'.mpr hd]
  rw [abs_of_pos hd] at h
  rw [← ofReal_mul (Real.sqrt_nonneg 2)]
  refine ofReal_le_ofReal ?_
  have hy3 : 0 < y ^ 3 / 2 := by positivity
  calc (√d)⁻¹ ≤ (√(y ^ 3 / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hy3) (Real.sqrt_le_sqrt (by linarith))
    _ = √2 * (y ^ 3) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div' _ zero_le_two, inv_div, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
    _ = √2 * y ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast_mul hy.le]; norm_num

theorem exists_enorm_sub_rpow_neg_half_mul_le {E : Type*} [NormedAddGroup E] {e₁ e₂ e₃ : E}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ z : E,
      ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) * ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ) ≤
        K * (‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ) + ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
  set δ := min (min ‖e₁ - e₂‖ ‖e₁ - e₃‖) ‖e₂ - e₃‖
  have hδ : 0 < δ := lt_min (lt_min (norm_sub_pos_iff.mpr h₁₂) (norm_sub_pos_iff.mpr h₁₃))
    (norm_sub_pos_iff.mpr h₂₃)
  set k := ENNReal.ofReal (δ / 2) ^ (-2⁻¹ : ℝ)
  have hk : k ≠ ∞ := by simp [k, rpow_eq_top_iff, hδ]
  -- a point at distance at least `δ / 2` contributes a factor at most `k`
  have far {z e : E} (h : δ / 2 ≤ ‖z - e‖) : ‖z - e‖ₑ ^ (-2⁻¹ : ℝ) ≤ k :=
    rpow_le_rpow_of_nonpos (by rw [← ofReal_norm]; exact ofReal_le_ofReal h)
      (by norm_num)
  -- no point is within `δ / 2` of two of the `eᵢ`
  have near {z a b : E} (hab : δ ≤ ‖a - b‖) : δ / 2 ≤ ‖z - a‖ ∨ δ / 2 ≤ ‖z - b‖ := by
    by_contra! h
    have := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at this
    linarith
  refine ⟨k * k, mul_ne_top hk hk, fun z ↦ ?_⟩
  set h₁ := ‖z - e₁‖ₑ ^ (-2⁻¹ : ℝ)
  set h₂ := ‖z - e₂‖ₑ ^ (-2⁻¹ : ℝ)
  set h₃ := ‖z - e₃‖ₑ ^ (-2⁻¹ : ℝ)
  have hδ₁₂ : δ ≤ ‖e₁ - e₂‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁₃ : δ ≤ ‖e₁ - e₃‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂₃ : δ ≤ ‖e₂ - e₃‖ := min_le_right _ _
  by_cases f₁ : δ / 2 ≤ ‖z - e₁‖
  · by_cases f₂ : δ / 2 ≤ ‖z - e₂‖
    · calc h₁ * h₂ * h₃ ≤ k * k * h₃ := by gcongr <;> exact far ‹_›
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self
    · have f₃ := (near hδ₂₃).resolve_left f₂
      calc h₁ * h₂ * h₃ ≤ k * h₂ * k := by gcongr <;> exact far ‹_›
        _ = k * k * h₂ := by ring
        _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_add_self.trans le_self_add
  · have f₂ := (near hδ₁₂).resolve_left f₁
    have f₃ := (near hδ₁₃).resolve_left f₁
    calc h₁ * h₂ * h₃ ≤ h₁ * k * k := by gcongr <;> exact far ‹_›
      _ = k * k * h₁ := by ring
      _ ≤ k * k * (h₁ + h₂ + h₃) := by gcongr; exact le_self_add.trans le_self_add

end ENNReal

namespace Complex

/-- For a complex root, projection to its real part dominates the inverse
square-root singularity by a one-dimensional locally integrable function. -/
theorem projected_half_power (e : ℂ) (c R : ℝ) :
    ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ (-2⁻¹ : ℝ) < ∞ := by
  let f : ℝ → ℝ := fun x ↦ ‖x‖ ^ (-2⁻¹ : ℝ)
  have h0 : LocallyIntegrable f volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := (2 : ℝ)⁻¹) (by simp) (by norm_num)
    · exact Filter.Eventually.of_forall fun x ↦ by
        simp only [f, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · dsimp [f]
      fun_prop
  have hp := measurePreserving_sub_right (volume : Measure ℝ) e.re
  have htrans : LocallyIntegrable (fun x ↦ f (x - e.re)) volume := by
    apply (locallyIntegrable_map_homeomorph (Homeomorph.subRight e.re)).mp
    simpa only [Homeomorph.coe_subRight, hp.map_eq] using h0
  have hfin := (htrans.integrableOn_isCompact (isCompact_closedBall c R)).hasFiniteIntegral
  have hbound := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (x - e.re)) _)).mp hfin
  apply lt_of_le_of_lt _ hbound
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne e.re)] with x hx
  change ‖(x : ℂ) - e‖ₑ ^ (-2⁻¹ : ℝ) ≤ ENNReal.ofReal (‖x - e.re‖ ^ (-2⁻¹ : ℝ))
  rw [← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  apply ENNReal.rpow_le_rpow_of_nonpos _ (by norm_num)
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simpa [Real.norm_eq_abs] using abs_re_le_norm ((x : ℂ) - e)

end Complex

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ)

/-- The integral `∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)` of a Weierstrass curve over `ℝ`, where
`Ψ₂Sq(x) = 4x³ + b₂x² + 2b₄x + b₆` is the square of `2y + a₁x + a₃` on the curve, as a value in
`ℝ≥0∞`. It is finite for an elliptic curve (`WeierstrassCurve.realPeriodLIntegral_lt_top`), and
whenever it is finite it is half the real period `WeierstrassCurve.realPeriod`
(`WeierstrassCurve.ofReal_realPeriod`). -/
noncomputable def realPeriodLIntegral : ℝ≥0∞ :=
  ∫⁻ x in {x | 0 < W.Ψ₂Sq.eval x}, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹

/-- The **real period** `Ω(W)` of a Weierstrass curve over `ℝ`, defined as twice the real value of
`WeierstrassCurve.realPeriodLIntegral`. When that integral is finite, for instance for an elliptic
curve (`WeierstrassCurve.ofReal_realPeriod`), this is `Ω(W) = 2 ∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)`;
when it diverges, `Ω(W) = 0`. The motivation is that this integral computes `∫ |ω|` over the real
points, `ω = dx / (2y + a₁x + a₃)` being the invariant differential and the factor `2` counting the
two real points over each `x`. -/
noncomputable def realPeriod : ℝ :=
  2 * W.realPeriodLIntegral.toReal

/-- The defining integral of `WeierstrassCurve.realPeriodLIntegral`, over the set where
`Ψ₂Sq > 0`. -/
theorem realPeriodLIntegral_def :
    W.realPeriodLIntegral =
      ∫⁻ x in {x | 0 < W.Ψ₂Sq.eval x}, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ :=
  (rfl)

/-- The real period is twice the real value of `WeierstrassCurve.realPeriodLIntegral`. -/
theorem realPeriod_def : W.realPeriod = 2 * W.realPeriodLIntegral.toReal :=
  (rfl)

/-! ### The integrand -/

private theorem measurable_integrand :
    Measurable fun x ↦ ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ :=
  (W.Ψ₂Sq.continuous.measurable.sqrt.inv).ennreal_ofReal

private theorem support_integrand :
    Function.support (fun x ↦ ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹) = {x | 0 < W.Ψ₂Sq.eval x} := by
  ext x
  simp [ENNReal.ofReal_eq_zero, Real.sqrt_pos]

/-- The integrand of the real period vanishes off the set `Ψ₂Sq(x) > 0`, so the integral may be
taken over all of `ℝ`. -/
theorem realPeriodLIntegral_eq_lintegral :
    W.realPeriodLIntegral = ∫⁻ x, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ :=
  setLIntegral_eq_of_support_subset (W.support_integrand ▸ subset_rfl)

/-- The integral of the real period is positive, for every Weierstrass curve over `ℝ`: the cubic
`Ψ₂Sq` has leading coefficient `4`, so it is positive on a half-line. -/
theorem realPeriodLIntegral_pos : 0 < W.realPeriodLIntegral := by
  rw [realPeriodLIntegral_eq_lintegral, lintegral_pos_iff_support W.measurable_integrand,
    support_integrand]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have hdeg : 0 < W.Ψ₂Sq.degree := by
    rw [degree_eq_natDegree (fun h ↦ by simpa [h] using W.leadingCoeff_Ψ₂Sq h4),
      W.natDegree_Ψ₂Sq h4]
    norm_num
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((W.Ψ₂Sq.tendsto_atTop_of_leadingCoeff_nonneg hdeg
      (by rw [W.leadingCoeff_Ψ₂Sq h4]; norm_num)).eventually_gt_atTop 0)
  calc (0 : ℝ≥0∞) < volume (Ioi M) := by simp
    _ ≤ volume {x | 0 < W.Ψ₂Sq.eval x} := measure_mono fun x hx ↦ hM x (le_of_lt hx)

/-! ### Finiteness -/

/-- On an elliptic curve, `|Ψ₂Sq(x)| = 4 |x - e₁| |x - e₂| |x - e₃|` for the three distinct complex
roots `eᵢ` of `Ψ₂Sq`, which are distinct since the discriminant of `Ψ₂Sq` is `16 Δ ≠ 0`. -/
private theorem exists_norm_eval_Ψ₂Sq_eq [W.IsElliptic] :
    ∃ e₁ e₂ e₃ : ℂ, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ ∀ x : ℝ,
      ‖W.Ψ₂Sq.eval x‖ = 4 * (‖(x : ℂ) - e₁‖ * ‖(x : ℂ) - e₂‖ * ‖(x : ℂ) - e₃‖) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by norm_num [twoTorsionPolynomial]
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp
    (IsAlgClosed.splits _)
  have hdisc := Cubic.discr_eq_prod_three_roots ha h3
  rw [twoTorsionPolynomial_discr] at hdisc
  have hne : (Complex.ofRealHom (16 * W.Δ)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (mul_ne_zero (by norm_num) W.isUnit_Δ.ne_zero)
  rw [hdisc] at hne
  have hprod := pow_ne_zero_iff (n := 2) (by norm_num) |>.mp hne
  simp only [mul_ne_zero_iff, sub_ne_zero] at hprod
  obtain ⟨⟨⟨-, h₁₂⟩, h₁₃⟩, h₂₃⟩ := hprod
  refine ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, fun x ↦ ?_⟩
  have hx := congrArg (Polynomial.eval (x : ℂ)) (Cubic.eq_prod_three_roots ha h3)
  rw [Cubic.map_toPoly, ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe] at hx
  rw [Ψ₂Sq_eq, ← Complex.norm_real, hx]
  simp [twoTorsionPolynomial, mul_assoc]

/-- Near the roots of `Ψ₂Sq`, the integrand of the real period is at most a constant times
`∑ᵢ |x - eᵢ|^(-1/2)`, so its integral over a bounded interval is finite. -/
private theorem setLIntegral_closedBall_lt_top {e₁ e₂ e₃ : ℂ} (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃)
    (hfac : ∀ x : ℝ, ‖W.Ψ₂Sq.eval x‖ = 4 * (‖(x : ℂ) - e₁‖ * ‖(x : ℂ) - e₂‖ * ‖(x : ℂ) - e₃‖))
    (R : ℝ) :
    ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ < ∞ := by
  obtain ⟨K, hK, hle⟩ := ENNReal.exists_enorm_sub_rpow_neg_half_mul_le h₁₂ h₁₃ h₂₃
  have hmeas (e : ℂ) : Measurable fun x : ℝ ↦ ‖(x : ℂ) - e‖ₑ ^ (-2⁻¹ : ℝ) := by fun_prop
  have hfin (e : ℂ) := Complex.projected_half_power e 0 R
  calc ∫⁻ x in Metric.closedBall 0 R, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹
      ≤ ∫⁻ x : ℝ in Metric.closedBall 0 R, K * (‖(x : ℂ) - e₁‖ₑ ^ (-2⁻¹ : ℝ) +
          ‖(x : ℂ) - e₂‖ₑ ^ (-2⁻¹ : ℝ) + ‖(x : ℂ) - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
        refine lintegral_mono fun x ↦ (ENNReal.ofReal_inv_sqrt_le_enorm_rpow _).trans ?_
        refine (ENNReal.rpow_le_rpow_of_nonpos
          (x := ‖(x : ℂ) - e₁‖ₑ * ‖(x : ℂ) - e₂‖ₑ * ‖(x : ℂ) - e₃‖ₑ) ?_ (by norm_num)).trans ?_
        · have h0 : 0 ≤ ‖(x : ℂ) - e₁‖ * ‖(x : ℂ) - e₂‖ * ‖(x : ℂ) - e₃‖ := by positivity
          simp only [← ofReal_norm]
          rw [hfac, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)
            enorm_ne_top, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top]
          exact hle x
    _ = K * ((∫⁻ x : ℝ in Metric.closedBall 0 R, ‖(x : ℂ) - e₁‖ₑ ^ (-2⁻¹ : ℝ)) +
          (∫⁻ x : ℝ in Metric.closedBall 0 R, ‖(x : ℂ) - e₂‖ₑ ^ (-2⁻¹ : ℝ)) +
          ∫⁻ x : ℝ in Metric.closedBall 0 R, ‖(x : ℂ) - e₃‖ₑ ^ (-2⁻¹ : ℝ)) := by
        rw [lintegral_const_mul' _ _ hK, lintegral_add_left (f := fun x : ℝ ↦
          ‖(x : ℂ) - e₁‖ₑ ^ (-2⁻¹ : ℝ) + ‖(x : ℂ) - e₂‖ₑ ^ (-2⁻¹ : ℝ)) ((hmeas e₁).add (hmeas e₂)),
          lintegral_add_left (hmeas e₁)]
    _ < ∞ := ENNReal.mul_lt_top hK.lt_top <| ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hfin e₁, hfin e₂⟩, hfin e₃⟩

/-- Far from the roots of `Ψ₂Sq`, where each `|x - eᵢ|` is at least `(1 + |x|) / 2`, the integrand
of the real period is at most `√2 (1 + |x|)^(-3/2)`, so its integral is finite. -/
private theorem setLIntegral_compl_closedBall_lt_top {e₁ e₂ e₃ : ℂ}
    (hfac : ∀ x : ℝ, ‖W.Ψ₂Sq.eval x‖ = 4 * (‖(x : ℂ) - e₁‖ * ‖(x : ℂ) - e₂‖ * ‖(x : ℂ) - e₃‖)) :
    ∫⁻ x in (Metric.closedBall 0 (2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) + 1))ᶜ,
      ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹ < ∞ := by
  set R := 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) + 1
  set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal √2 * ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 / 2 : ℝ)))
  calc ∫⁻ x in (Metric.closedBall 0 R)ᶜ, ENNReal.ofReal (√(W.Ψ₂Sq.eval x))⁻¹
      ≤ ∫⁻ x in (Metric.closedBall 0 R)ᶜ, F x := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦ ?_)
        refine ENNReal.ofReal_inv_sqrt_le_of_pow_three_le (by positivity) ?_
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        -- each `|x - eᵢ|` is at least `(1 + |x|) / 2`
        have hfar (e : ℂ) (he : 2 * ‖e‖ + 1 ≤ R) : (1 + ‖x‖) / 2 ≤ ‖(x : ℂ) - e‖ := by
          have := norm_sub_norm_le (x : ℂ) e
          rw [Complex.norm_real] at this
          linarith
        have h₁ := hfar e₁ (by linarith [norm_nonneg e₂, norm_nonneg e₃])
        have h₂ := hfar e₂ (by linarith [norm_nonneg e₁, norm_nonneg e₃])
        have h₃ := hfar e₃ (by linarith [norm_nonneg e₁, norm_nonneg e₂])
        have hy : 0 ≤ (1 + ‖x‖) / 2 := by positivity
        rw [← Real.norm_eq_abs, hfac]
        nlinarith [mul_le_mul (mul_le_mul h₁ h₂ hy (hy.trans h₁)) h₃ hy
          (mul_nonneg (hy.trans h₁) (hy.trans h₂))]
    _ ≤ ∫⁻ x, F x := setLIntegral_le_lintegral _ _
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (finite_integral_one_add_norm (by norm_num))

/-- **The real period integral of an elliptic curve is finite.** -/
theorem realPeriodLIntegral_lt_top [W.IsElliptic] : W.realPeriodLIntegral < ∞ := by
  obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, hfac⟩ := W.exists_norm_eval_Ψ₂Sq_eq
  rw [realPeriodLIntegral_eq_lintegral, ← lintegral_add_compl _
    (Metric.isClosed_closedBall (x := (0 : ℝ)) (ε := 2 * (‖e₁‖ + ‖e₂‖ + ‖e₃‖) + 1)).measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨W.setLIntegral_closedBall_lt_top h₁₂ h₁₃ h₂₃ hfac _,
    W.setLIntegral_compl_closedBall_lt_top hfac⟩

/-- On an elliptic curve, the real period is exactly twice the integral
`∫_{Ψ₂Sq(x) > 0} dx / √Ψ₂Sq(x)`. -/
theorem ofReal_realPeriod [W.IsElliptic] :
    ENNReal.ofReal W.realPeriod = 2 * W.realPeriodLIntegral := by
  rw [realPeriod, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_toReal W.realPeriodLIntegral_lt_top.ne, ENNReal.ofReal_ofNat]

/-- **The real period of an elliptic curve is positive.** -/
theorem realPeriod_pos [W.IsElliptic] : 0 < W.realPeriod :=
  mul_pos two_pos <|
    ENNReal.toReal_pos W.realPeriodLIntegral_pos.ne' W.realPeriodLIntegral_lt_top.ne

/-- The real-place integral used literally in the registered number-field BSD formula. -/
theorem realPeriod_eq_registered_bochner :
    W.realPeriod = 2 * ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by
  rw [realPeriod_def, realPeriodLIntegral_eq_lintegral,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
      (W.Ψ₂Sq.continuous.measurable.sqrt.inv.aestronglyMeasurable)]

theorem registered_real_integrable [W.IsElliptic] :
    Integrable (fun x : ℝ ↦ (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹) volume := by
  refine ⟨W.Ψ₂Sq.continuous.measurable.sqrt.inv.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))).mpr
  rw [← realPeriodLIntegral_eq_lintegral]
  exact W.realPeriodLIntegral_lt_top

theorem registered_real_factor_pos [W.IsElliptic] :
    0 < 2 * ∫ x : ℝ, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ :=
  W.realPeriod_eq_registered_bochner ▸ W.realPeriod_pos

end WeierstrassCurve

#print axioms WeierstrassCurve.realPeriod_eq_registered_bochner
#print axioms WeierstrassCurve.registered_real_integrable
#print axioms WeierstrassCurve.registered_real_factor_pos
