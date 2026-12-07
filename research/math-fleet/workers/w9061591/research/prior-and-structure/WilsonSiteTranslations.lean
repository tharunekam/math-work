import WilsonNormalization
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Spatial translations of the finite periodic Wilson measure

Reindexing all outgoing links applies a measurable permutation of the
finite product. It commutes with the oriented plaquette and reindexes
the full action by the same site translation.
-/

namespace W9061591.WilsonTranslations

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped ENNReal BigOperators

def reindex {l : ℕ+} (a : Site l) (D : Type*) : Site l × D ≃ Site l × D where
  toFun k := (k.1-a,k.2)
  invFun k := (k.1+a,k.2)
  left_inv := by rintro ⟨x,d⟩; simp
  right_inv := by rintro ⟨x,d⟩; simp

noncomputable def shift {g : GaugeGroup} {l : ℕ+} (a : Site l) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.arrowCongr' (reindex a Axis) (MeasurableEquiv.refl g.image)

theorem shift_apply {g : GaugeGroup} {l : ℕ+} (a : Site l) (U : Configuration g l) (k : Site l × Axis) :
    shift a U k = U (k.1+a,k.2) := rfl

theorem plaquette_shift {g : GaugeGroup} {l : ℕ+} (a : Site l) (U : Configuration g l)
    (x : Site l) (i j : Axis) : plaquette (shift a U) x i j = plaquette U (x+a) i j := by
  simp only [plaquette,shift_apply,add_right_comm x]

theorem energy_shift {g : GaugeGroup} {l : ℕ+} (a : Site l) (U : Configuration g l) :
    wilsonEnergy (shift a U) = wilsonEnergy U := by
  unfold wilsonEnergy
  simp only [plaquette_shift]
  exact (reindex a Directions).symm.sum_comp
    (fun p => 1-(plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace.re/((g.n+1 : ℕ) : ℝ))

theorem prior_shift {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (a : Site l) : MeasurePreserving (shift a)
      (Measure.pi (fun _ : Site l × Axis => haar)) (Measure.pi (fun _ : Site l × Axis => haar)) :=
  measurePreserving_arrowCongr' (fun _ : Site l × Axis => haar) (fun _ => haar)
    (reindex a Axis) (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

theorem law_shift {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (a : Site l) : MeasurePreserving (shift a) (wilsonLaw g l β haar) (wilsonLaw g l β haar) := by
  let T : Configuration g l ≃ᵐ Configuration g l := shift a
  let μ : Measure (Configuration g l) := Measure.pi fun _ => haar
  let Z := ∫ U, Real.exp (-β * wilsonEnergy U) ∂μ
  let w := fun U : Configuration g l => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U)/Z)
  have mp : MeasurePreserving T μ μ := prior_shift haar a
  have same (U : Configuration g l) : w (T U) = w U := by simp only [w,T,energy_shift]
  change MeasurePreserving T (μ.withDensity w) (μ.withDensity w)
  refine ⟨T.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (T.measurable hs),withDensity_apply _ hs]
  simpa only [same] using mp.setLIntegral_comp_preimage_emb T.measurableEmbedding w s

theorem site_integral_eq {g : GaugeGroup} {l : ℕ+} (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (f : g.image → ℝ) (x y : Site l) (i j : Axis) :
    (∫ U, f (plaquette U x i j) ∂wilsonLaw g l β haar) =
    ∫ U, f (plaquette U y i j) ∂wilsonLaw g l β haar := by
  have t := (law_shift (l := l) β haar (x-y)).integral_comp' (fun U => f (plaquette U y i j))
  have eqn : y+(x-y) = x := by abel
  simpa only [plaquette_shift,eqn] using t

end W9061591.WilsonTranslations
