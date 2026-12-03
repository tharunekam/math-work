import CostBounds

/-!
# Integrability of the matching transform on its open left half-plane

We use the cyclic-shift bound for every matching size. The finite product
step uses restricted product measures and one-dimensional exponential tails,
as in the k = 1 cone argument of team newproblem2's reduction (PR 172896).
-/

namespace Wastlund.MomentIntegrability

open MeasureTheory Set OMA.S_arxiv_2602_07563 Wastlund.CostBounds
open scoped BigOperators

private abbrev orthant (m n : ℕ) : Set (Costs m n) := {a | ∀ i j, 0 ≤ a i j}
private abbrev total {m n : ℕ} (a : Costs m n) : ℝ := ∑ i, ∑ j, a i j

private theorem orthant_eq (m n : ℕ) :
    orthant m n = univ.pi (fun _ : Fin m => univ.pi (fun _ : Fin n => Ici (0 : ℝ))) := by
  ext a
  simp only [orthant, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]

private theorem measurable_orthant (m n : ℕ) : MeasurableSet (orthant m n) := by
  rw [orthant_eq]
  exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ici

private theorem product_integrableOn {ι E : Type*} [Fintype ι] [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {f : E → ℝ} {s : Set E} (h : IntegrableOn f s) :
    IntegrableOn (fun x : ι → E => ∏ i, f (x i)) (univ.pi fun _ => s) := by
  classical
  change Integrable _ ((Measure.pi fun _ : ι => (volume : Measure E)).restrict _)
  rw [Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => h

private theorem exp_decay {m n : ℕ} {c : ℝ} (hc : c < 0) :
    IntegrableOn (fun a : Costs m n => Real.exp (c * total a)) (orthant m n) := by
  have hx : IntegrableOn (fun x : ℝ => Real.exp (c*x)) (Ici (0:ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi hc 0)
  have h := product_integrableOn (ι := Fin m) (product_integrableOn (ι := Fin n) hx)
  simpa only [orthant_eq, total, Finset.mul_sum, Real.exp_sum] using h

theorem integrableOn_momentGF_integrand {k m n : ℕ} (hk : 0 < k)
    (hkm : k ≤ m) (hkn : k ≤ n) {z : ℂ} (hz : z.re < (m : ℝ) * n / k) :
    IntegrableOn (fun a : Costs m n =>
      Complex.exp (z * (minCost k a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ)))
      {a | ∀ i j, 0 ≤ a i j} := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le hk hkm
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hk hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let q : ℝ := (k : ℝ) / (m * (n : ℝ))
  have hc : max z.re 0 * q - 1 < 0 := by
    apply sub_neg.mpr
    dsimp [q]
    rw [← mul_div_assoc, div_lt_one (mul_pos hm hn)]
    rcases le_total 0 z.re with hr | hr
    · rwa [max_eq_left hr, ← lt_div_iff₀ hk']
    · simpa [max_eq_right hr] using mul_pos hm hn
  have hmeas : Continuous (fun a : Costs m n =>
      Complex.exp (z * (minCost k a : ℂ) - (total a : ℂ))) := by
    have hmin := continuous_minCost hkm hkn
    unfold total
    fun_prop
  apply (exp_decay (m := m) (n := n) hc).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurable_orthant m n)] with a ha
  have hlo := minCost_nonneg hkm hkn a ha
  have hhi : minCost k a ≤ q * total a := minCost_le_average hkm hkn a
  have hmul : z.re * minCost k a ≤ max z.re 0 * (q * total a) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlo).trans
      (mul_le_mul_of_nonneg_left hhi (le_max_right _ _))
  rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply Real.exp_le_exp.mpr
  linarith only [hmul]

private noncomputable def density {m n : ℕ} (a : Costs m n) : ENNReal :=
  ENNReal.ofReal (Real.exp (-total a))

private noncomputable def costMeasure (m n : ℕ) : Measure (Costs m n) :=
  (volume.restrict (orthant m n)).withDensity density

private theorem density_measurable (m n : ℕ) : Measurable (density (m := m) (n := n)) := by
  unfold density total
  fun_prop

private theorem density_lt_top {m n : ℕ} (a : Costs m n) : density a < ⊤ :=
  ENNReal.ofReal_lt_top

private theorem mem_integrableExpSet {k m n : ℕ} (hk : 0 < k)
    (hkm : k ≤ m) (hkn : k ≤ n) {t : ℝ} (ht : t < (m : ℝ) * n / k) :
    t ∈ ProbabilityTheory.integrableExpSet (minCost k) (costMeasure m n) := by
  change Integrable (fun a : Costs m n => Real.exp (t * minCost k a)) _
  unfold costMeasure
  rw [integrable_withDensity_iff_integrable_smul' (density_measurable m n)
    (Filter.Eventually.of_forall density_lt_top)]
  have h := (integrableOn_momentGF_integrand hk hkm hkn
    (z := (t : ℂ)) (by simpa using ht)).norm
  refine h.congr (Filter.Eventually.of_forall fun a => ?_)
  simp only [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, density, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    smul_eq_mul, ← Real.exp_add]
  congr 1
  change t * minCost k a - total a = -total a + t * minCost k a
  ring

private theorem momentGF_eq_complexMGF (k m n : ℕ) :
    momentGF k m n = ProbabilityTheory.complexMGF (minCost k) (costMeasure m n) := by
  funext z
  unfold momentGF ProbabilityTheory.complexMGF costMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (density_measurable m n)
    (Filter.Eventually.of_forall density_lt_top)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [density, ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  change z * (minCost k a : ℂ) - (total a : ℂ) = -(total a : ℂ) + z * (minCost k a : ℂ)
  ring

theorem analyticOnNhd_momentGF {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) :
    AnalyticOnNhd ℂ (momentGF k m n) {z : ℂ | z.re < (m : ℝ) * n / k} := by
  rw [momentGF_eq_complexMGF]
  intro z hz
  apply ProbabilityTheory.analyticAt_complexMGF
  have hs : Iio ((m : ℝ) * n / k) ⊆
      ProbabilityTheory.integrableExpSet (minCost k) (costMeasure m n) :=
    fun _ ht => mem_integrableExpSet hk hkm hkn ht
  exact interior_maximal hs isOpen_Iio hz

theorem continuousOn_momentGF {k m n : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) :
    ContinuousOn (momentGF k m n) {z : ℂ | z.re < (m : ℝ) * n / k} :=
  (analyticOnNhd_momentGF hk hkm hkn).continuousOn

end Wastlund.MomentIntegrability
