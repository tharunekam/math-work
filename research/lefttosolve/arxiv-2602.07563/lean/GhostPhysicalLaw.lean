import ExponentialBoard
import AdaptiveRace
import PhysicalUniqueness

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostPhysicalLaw
open WastlundExponentialBoard WastlundExponentialMinimum WastlundAdaptiveRace

variable {E R C : Type*} [Fintype E] [Fintype R] [Fintype C]

lemma axisRate (a : ℝ) : expMeasure a =
    axis.withDensity (fun x => ENNReal.ofReal (a * Real.exp (-(a*x)))) := by
  change volume.withDensity (exponentialPDF a) = (volume.restrict (Ici (0:ℝ))).withDensity _
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  rw [exponentialPDF_eq]
  by_cases h : 0 ≤ x <;> simp [h, Set.mem_Ici]

lemma axisRateIntegrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x => a * Real.exp (-(a*x))) axis := by
  have h : IntegrableOn (fun x : ℝ => Real.exp ((-a) * x)) (Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
  simpa [axis,IntegrableOn,neg_mul] using (h.const_mul a)

theorem density (a : E → ℝ) (ha : ∀ i, 0 < a i) :
    Measure.pi (fun i => expMeasure (a i)) =
      (Measure.pi (fun _ : E => axis)).withDensity
        (fun x => ENNReal.ofReal (∏ i, a i * Real.exp (-(a i*x i)))) := by
  classical
  letI (i : E) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  let f (i : E) (x : ℝ) := a i * Real.exp (-(a i*x))
  have hn (i : E) (x : ℝ) : 0 ≤ f i x := mul_nonneg (ha i).le (Real.exp_nonneg _)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hf : Integrable (fun x : E → ℝ => ∏ i, f i (x i))
      (Measure.pi (fun i => axis.restrict (s i))) :=
    Integrable.fintype_prod (fun i => (axisRateIntegrable _ (ha i)).restrict)
  have hnn (x : E → ℝ) : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg fun i _ => hn i _
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hnn)]
  rw [integral_fintype_prod_eq_prod f]
  have hh (i : E) : expMeasure (a i) (s i) = ENNReal.ofReal (∫ x in s i, f i x ∂axis) := by
    rw [axisRate, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (axisRateIntegrable _ (ha i)).restrict
      (Filter.Eventually.of_forall (hn i))).symm
  simp_rw [hh]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hn i)

theorem flatAC (a : E → ℝ) (ha : ∀ i, 0 < a i) : Measure.pi (fun i => expMeasure (a i)) ≪ volume := by
  rw [density a ha]
  apply (withDensity_absolutelyContinuous _ _).trans
  change Measure.pi (fun _ : E => (volume : Measure ℝ).restrict (Ici 0)) ≪ _
  rw [← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self.absolutelyContinuous

def flatten (v : Board R C) (e : Option R × C) : ℝ :=
  e.1.elim (v e.2).1 (v e.2).2

theorem measurableFlatten : Measurable (flatten (R := R) (C := C)) := by
  apply measurable_pi_iff.mpr
  rintro ⟨o,c⟩
  cases o with
  | none => exact measurable_fst.comp (measurable_pi_apply c)
  | some r => exact (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c))

theorem flattenLaw (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (flatten (R := R) (C := C))
      (WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1))
      (Measure.pi fun e : Option R × C => expMeasure (e.1.elim a (fun _ => 1))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (e : Option R × C) : IsProbabilityMeasure (expMeasure (e.1.elim a (fun _ => 1))) :=
    isProbabilityMeasure_expMeasure (by cases e.1 <;> simp [ha])
  refine ⟨measurableFlatten, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurableFlatten (MeasurableSet.univ_pi hs)]
  let T (c : C) := (s (none,c)) ×ˢ (univ.pi fun r : R => s (some r,c))
  have hset : flatten ⁻¹' (univ.pi s) = univ.pi T := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · intro h c
      exact ⟨h (none,c), fun r _ => h (some r,c)⟩
    · intro h
      rintro ⟨o,c⟩
      cases o with
      | none => exact (h c).1
      | some r => exact (h c).2 r (mem_univ _)
  rw [hset, WastlundAdaptiveRace.boardLaw, Measure.pi_pi]
  simp only [T, raceLaw, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib,
    Fintype.prod_prod_type, Fintype.prod_option, Option.elim_none, Option.elim_some]
  congr 1
  exact Finset.prod_comm

theorem actualDistinct (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ s t : Finset (Option R × C), (∑ e ∈ s, flatten v e) = ∑ e ∈ t, flatten v e → s=t := by
  have hr (e : Option R × C) : 0 < e.1.elim a (fun _ => (1:ℝ)) := by cases e.1 <;> simp [ha]
  have h := WastlundPhysicalUniqueness.allDistinct _ (flatAC _ hr)
  exact (flattenLaw (R := R) (C := C) a ha).quasiMeasurePreserving.ae h

end WastlundGhostPhysicalLaw
