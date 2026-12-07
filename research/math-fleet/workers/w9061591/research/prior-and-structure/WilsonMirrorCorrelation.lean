import WilsonPeriodicReflection
import WilsonReflectionTrace

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory

theorem boundary_correlation_lower {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h)
    (even : l.val=2*h) (t : Axis) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (F B : Configuration g l → ℝ)
    (cf : Continuous F) (cb : Continuous B)
    (hf : HalfObservable h t (fun U => (F U : ℂ))) (hb : HalfObservable h t (fun U => (B U : ℂ)))
    (fixed : ∀ U, B (reflectConfig t U) = B U) (unit : (∫ U, (B U)^2 ∂wilsonLaw g l β haar) = 1) :
    (∫ U, F U * B U ∂wilsonLaw g l β haar)^2 ≤
      ∫ U, F (reflectConfig t U) * F U ∂wilsonLaw g l β haar := by
  have := WilsonHaar.compact_image g
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let R := reflectConfig (g := g) (l := l) t
  have cr : Continuous R := continuous_reflectConfig t
  let c := ∫ U, F U * B U ∂μ
  have i0 : Integrable (fun U => F (R U)*F U) μ :=
    ((cf.comp cr).mul cf).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have i1 : Integrable (fun U => F (R U)*B U) μ :=
    ((cf.comp cr).mul cb).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have i2 : Integrable (fun U => F U*B U) μ :=
    (cf.mul cb).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have ib : Integrable (fun U => (B U)^2) μ :=
    (cb.pow 2).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have mp : MeasurePreserving R μ μ := haar_reflection_law t β haar
  have pull : (∫ U, F (R U)*B U ∂μ) = c := by
    have m : AEStronglyMeasurable (fun U => F U*B U) (μ.map R) := mp.map_eq.symm ▸ i2.aestronglyMeasurable
    have p := (integral_map mp.measurable.aemeasurable m).symm
    simpa only [mp.map_eq,show ∀ U, B (R U)=B U from fixed] using p
  let A (U : Configuration g l) : ℂ := ((F U-c*B U : ℝ) : ℂ)
  have cont : Continuous A := Complex.continuous_ofReal.comp (cf.sub (continuous_const.mul cb))
  have localA : HalfObservable h t A := by
    intro U V same
    have f := congrArg Complex.re (hf U V same)
    have b := congrArg Complex.re (hb U V same)
    change F U=F V at f
    change B U=B V at b
    simp only [A,f,b]
  have q := periodic_site_reflection_positive pos even t β haar cont localA
  have eq (U) : (star (A (R U)) * A U).re =
      F (R U)*F U - c*(F (R U)*B U+F U*B U) + c^2*(B U)^2 := by
    simp only [A,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re,
      show ∀ V, B (R V)=B V from fixed]
    ring
  change 0 ≤ ∫ U, (star (A (R U))*A U).re ∂μ at q
  simp_rw [eq] at q
  rw [integral_add (i0.sub ((i1.add i2).const_mul c)) (ib.const_mul (c^2)),
    integral_sub i0 ((i1.add i2).const_mul c),integral_const_mul,integral_const_mul,
    integral_add i1 i2,pull,unit] at q
  change c^2 ≤ ∫ U, F (R U)*F U ∂μ
  change 0 ≤ (∫ U, F (R U)*F U ∂μ)-c*(c+c)+c^2*1 at q
  linarith

end W9061591.WilsonReflection
end
