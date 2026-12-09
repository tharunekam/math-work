import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundExponentialBoard

theorem productDensity {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ ν : Measure E) [SigmaFinite μ] [SigmaFinite ν] (f : E → ℝ)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (f x))) :
    Measure.pi (fun _ : ι => ν) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x : ι → E => ENNReal.ofReal (∏ i, f (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hfi : Integrable (fun x : ι → E => ∏ i, f (x i))
      (Measure.pi (fun i => μ.restrict (s i))) :=
    Integrable.fintype_prod (fun i => hf.restrict)
  have hnn : ∀ x : ι → E, 0 ≤ ∏ i, f (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => hn (x i))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hnn)]
  rw [integral_fintype_prod_eq_prod (fun _ : ι => f)]
  have hpart (i : ι) : ν (s i) = ENNReal.ofReal (∫ x in s i, f x ∂μ) := by
    rw [hν, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal hf.restrict (Filter.Eventually.of_forall hn)).symm
  simp_rw [hpart]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hn)

abbrev axis : Measure ℝ := volume.restrict (Ici 0)

theorem unitExponentialDensity :
    expMeasure 1 = axis.withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  change volume.withDensity (exponentialPDF 1) = (volume.restrict (Ici (0:ℝ))).withDensity _
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  rw [exponentialPDF_eq]
  by_cases h : 0 ≤ x
  · simp [h, Set.mem_Ici]
  · simp [h, Set.mem_Ici]

theorem axisIntegrable : Integrable (fun x : ℝ => Real.exp (-x)) axis := by
  have h : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by norm_num) 0)
  simpa [axis, IntegrableOn] using h

abbrev rowLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => expMeasure 1)

abbrev boardLaw (m n : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin m => rowLaw n)

set_option maxHeartbeats 1200000 in
theorem boardDensity (m n : ℕ) :
    boardLaw m n =
     ((volume : Measure (Fin m → Fin n → ℝ)).restrict {a | ∀ i j, 0 ≤ a i j}).withDensity
       (fun a => ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let b : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => axis)
  let f : (Fin n → ℝ) → ℝ := fun r => ∏ j, Real.exp (-(r j))
  have hr : rowLaw n = b.withDensity (fun r => ENNReal.ofReal (f r)) :=
    productDensity (ι := Fin n) axis (expMeasure 1) (fun x : ℝ => Real.exp (-x))
      axisIntegrable (fun x => Real.exp_nonneg _) unitExponentialDensity
  have hf : Integrable f b := Integrable.fintype_prod (fun _ : Fin n => axisIntegrable)
  have hn (r : Fin n → ℝ) : 0 ≤ f r := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hb := productDensity (ι := Fin m) b (rowLaw n) f hf hn hr
  have he : {a : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ a i j} =
      univ.pi (fun _ : Fin m => univ.pi (fun _ : Fin n => Ici (0 : ℝ))) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
  have hrow : (volume : Measure (Fin n → ℝ)).restrict
      (univ.pi fun _ : Fin n => Ici (0 : ℝ)) = b := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict _ = _
    exact Measure.restrict_pi_pi _ _
  change Measure.pi (fun _ : Fin m => rowLaw n) = _
  rw [he]
  change _ = ((Measure.pi (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi]
  simp_rw [hrow]
  convert hb using 2
  funext a
  simp only [f, ← Real.exp_sum, Finset.sum_neg_distrib]

theorem registeredIntegral (m n : ℕ) (c : (Fin m → Fin n → ℝ) → ℝ) (z : ℂ) :
    (∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z * (c a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))) =
    ∫ a, Complex.exp (z * (c a : ℂ)) ∂boardLaw m n := by
  rw [boardDensity]
  have hm : Measurable (fun a : Fin m → Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  ring

end WastlundExponentialBoard
