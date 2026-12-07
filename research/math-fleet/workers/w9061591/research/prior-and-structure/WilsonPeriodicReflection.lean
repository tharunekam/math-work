import WilsonReflectionSquare

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter

theorem continuous_reflectConfig {g : GaugeGroup} {l : ℕ+} (t : Axis) :
    Continuous (reflectConfig (g := g) (l := l) t) := by
  apply continuous_pi
  intro k
  by_cases e : k.2=t
  · simpa only [reflectConfig,if_pos e] using
      (continuous_apply (corner t k.1,t) : Continuous (fun U : Configuration g l => U (corner t k.1,t))).inv
  · simpa only [reflectConfig,if_neg e] using
      (continuous_apply (reflected t k.1,k.2) : Continuous (fun U : Configuration g l => U (reflected t k.1,k.2)))

theorem periodic_site_reflection_positive {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h)
    (even : l.val=2*h) (t : Axis) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {F : Configuration g l → ℂ}
    (continuous : Continuous F) (half : HalfObservable h t F) :
    0 ≤ ∫ U, (star (F (reflectConfig t U)) * F U).re ∂wilsonLaw g l β haar := by
  have := WilsonHaar.compact_image g
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let π := Measure.pi (fun _ : Bond l => haar)
  let Z := ∫ U : Configuration g l, Real.exp (-β*wilsonEnergy U) ∂π
  let val (U : Configuration g l) := (star (F (reflectConfig t U)) * F U).re
  have hz : 0 < Z := WilsonNormalization.partition_pos β π
  have continuousW : Continuous (observableWeight t β F) := by
    unfold observableWeight
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul WilsonNormalization.energy_continuous).rexp)).mul
      ((continuous.comp (continuous_reflectConfig t)).star.mul continuous)
  have hi : Integrable (observableWeight t β F) π :=
    continuousW.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have square := site_square_integral pos even t β haar half hi
  have nn : 0 ≤ ∫ U, (observableWeight t β F U).re ∂π := by
    change 0 ≤ ∫ U, RCLike.re (observableWeight t β F U) ∂π
    rw [integral_re hi,square]
    exact integral_nonneg (fun _ => sq_nonneg _)
  let ρ (U : Configuration g l) := ENNReal.ofReal (Real.exp (-β*wilsonEnergy U)/Z)
  have measured : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul WilsonNormalization.energy_continuous.measurable)).div_const Z)
  change 0 ≤ ∫ U, val U ∂π.withDensity ρ
  rw [integral_withDensity_eq_integral_toReal_smul measured
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have equality (U : Configuration g l) : (ρ U).toReal • val U = Z⁻¹ * (observableWeight t β F U).re := by
    dsimp only [ρ,val,observableWeight]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hz.le),
      smul_eq_mul,Complex.re_ofReal_mul]
    ring
  simp_rw [equality,integral_const_mul]
  exact mul_nonneg (inv_nonneg.mpr hz.le) nn

end W9061591.WilsonReflection
end
