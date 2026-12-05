import BSDResearch.ComplexPeriodBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp

namespace BSDResearch.ComplexPeriod

open MeasureTheory Filter Set Asymptotics
open scoped Topology

/-- A complex simple pole is locally integrable for ordinary area measure. -/
theorem locallyIntegrable_simple_pole (a : ℂ) :
    LocallyIntegrable (fun z : ℂ ↦ (z - a)⁻¹) volume := by
  have h0 : LocallyIntegrable (fun z : ℂ ↦ z⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
    · exact Eventually.of_forall fun z ↦ by simp [Real.rpow_neg_one]
    · exact (measurable_id.inv).aestronglyMeasurable
  have hp := measurePreserving_sub_right (volume : Measure ℂ) a
  apply (locallyIntegrable_map_homeomorph (Homeomorph.subRight a)).mp
  simpa only [Homeomorph.coe_subRight, hp.map_eq] using h0

/-- Partial fractions handle all three singularities on any compact set. -/
theorem locallyIntegrable_reciprocal_cubic (a b c : ℂ) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    LocallyIntegrable (fun z : ℂ ↦ ((z-a) * (z-b) * (z-c))⁻¹) volume := by
  have ha := (locallyIntegrable_simple_pole a).smul (((a-b)*(a-c))⁻¹)
  have hb := (locallyIntegrable_simple_pole b).smul (((b-a)*(b-c))⁻¹)
  have hc := (locallyIntegrable_simple_pole c).smul (((c-a)*(c-b))⁻¹)
  apply ((ha.add hb).add hc).congr
  filter_upwards [volume.ae_ne a, volume.ae_ne b, volume.ae_ne c] with z hza hzb hzc
  change ((a-b)*(a-c))⁻¹ * (z-a)⁻¹ + ((b-a)*(b-c))⁻¹ * (z-b)⁻¹ +
    ((c-a)*(c-b))⁻¹ * (z-c)⁻¹ = _
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm,
    sub_ne_zero.mpr hza, sub_ne_zero.mpr hzb, sub_ne_zero.mpr hzc] <;> ring

/-- The decay of the reciprocal of a cubic at infinity is integrable in two real dimensions. -/
theorem reciprocal_cubic_integrable (a b c : ℂ) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    Integrable (fun z : ℂ ↦ ((z-a) * (z-b) * (z-c))⁻¹) volume := by
  have hj : Integrable (fun z : ℂ ↦ (1 + ‖z‖) ^ (-(3 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  refine (locallyIntegrable_reciprocal_cubic a b c hab hac hbc).integrable_of_isBigO_cocompact
      (g := fun z : ℂ ↦ (1 + ‖z‖) ^ (-(3 : ℝ))) ?_ (hj.integrableAtFilter _)
  apply isBigO_iff.mpr
  refine ⟨64, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
    (1 + 2 * (‖a‖ + ‖b‖ + ‖c‖))] with z hz
  have h1 : 1 ≤ ‖z‖ := by linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  have hpos : 0 < ‖z‖ := by linarith
  have ht := (tail_density_bounds a b c z hpos
    (by linarith [norm_nonneg b, norm_nonneg c])
    (by linarith [norm_nonneg a, norm_nonneg c])
    (by linarith [norm_nonneg a, norm_nonneg b])).2
  have hbr : (1 + ‖z‖) ^ (-(3 : ℝ)) = ((1 + ‖z‖) ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  simp only [norm_inv, norm_mul, hbr, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (1 + ‖z‖) ^ (3 : ℕ))]
  apply ht.trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (1 + ‖z‖) ^ 3 ≤ (2 * ‖z‖) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith [hpow]

/-- The exact integrand used at each complex place by the registered number-field BSD formula. -/
theorem complex_period_integrable (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    Integrable (fun z : ℂ ↦ ‖W.Ψ₂Sq.eval z‖⁻¹) volume := by
  obtain ⟨a,b,c,hab,hac,hbc,hfac⟩ := three_roots W
  have hr := ((reciprocal_cubic_integrable a b c hab hac hbc).norm).const_mul (4 : ℝ)⁻¹
  apply hr.congr
  exact Eventually.of_forall fun z ↦ by simp [hfac z, norm_mul, norm_inv, mul_inv_rev, mul_assoc,
    mul_comm, mul_left_comm]

theorem complex_period_pos (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    0 < 4 * ∫ z : ℂ, ‖W.Ψ₂Sq.eval z‖⁻¹ := by
  apply mul_pos (by norm_num)
  apply (integral_pos_iff_support_of_nonneg (fun z ↦ inv_nonneg.mpr (norm_nonneg _))
    (complex_period_integrable W)).mpr
  obtain ⟨a,b,c,_,_,_,hfac⟩ := three_roots W
  have hs : Function.support (fun z : ℂ ↦ ‖W.Ψ₂Sq.eval z‖⁻¹) =ᵐ[volume] Set.univ := by
    apply ae_eq_univ.mpr
    filter_upwards [volume.ae_ne a, volume.ae_ne b, volume.ae_ne c] with z ha hb hc
    simp [Function.mem_support, hfac z, sub_ne_zero.mpr ha, sub_ne_zero.mpr hb, sub_ne_zero.mpr hc]
  rw [measure_congr hs]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

end BSDResearch.ComplexPeriod

#print axioms BSDResearch.ComplexPeriod.locallyIntegrable_simple_pole
#print axioms BSDResearch.ComplexPeriod.locallyIntegrable_reciprocal_cubic
#print axioms BSDResearch.ComplexPeriod.reciprocal_cubic_integrable
#print axioms BSDResearch.ComplexPeriod.complex_period_integrable
#print axioms BSDResearch.ComplexPeriod.complex_period_pos
