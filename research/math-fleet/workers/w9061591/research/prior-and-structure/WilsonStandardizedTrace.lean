import WilsonTraceVariance
import WilsonPlaquetteObservable

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonLocalEnergy MeasureTheory ProbabilityTheory

noncomputable def standard {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  (f x-(∫ y, f y ∂μ))/Real.sqrt (variance f μ)

theorem standard_first {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) : (∫ x, standard μ f x ∂μ) = 0 := by
  simp only [standard,integral_div]
  rw [integral_sub hf (integrable_const _)]
  simp

theorem standard_second {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (hv : 0 < variance f μ) :
    (∫ x, (standard μ f x)^2 ∂μ) = 1 := by
  simp only [standard,div_pow,Real.sq_sqrt hv.le,integral_div]
  rw [← variance_eq_integral hf.aemeasurable,div_self hv.ne']

theorem standard_square_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {v K D : ℝ} (hv : 0 < variance f μ) (hK : 0 ≤ K)
    (compare : v ≤ K*variance f μ) (D0 : 0 ≤ D) (sup : ∀ x, |f x| ≤ D) (x : X) :
    v*(standard μ f x)^2 ≤ (2*D)^2*K := by
  have mean : |∫ z, f z ∂μ| ≤ D := by
    simpa [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun z => (show ‖f z‖ ≤ D by simpa only [Real.norm_eq_abs] using sup z)))
  have centered : |f x-∫ z, f z ∂μ| ≤ 2*D := (abs_sub _ _).trans (by linarith [sup x])
  have scaled : variance f μ * standard μ f x ^ 2 = (f x-∫ z, f z ∂μ)^2 := by
    simp only [standard,div_pow,Real.sq_sqrt hv.le]
    field_simp [hv.ne']
  calc
    v*standard μ f x^2 ≤ (K*variance f μ)*standard μ f x^2 := mul_le_mul_of_nonneg_right compare (sq_nonneg _)
    _ = K*(f x-∫ z, f z ∂μ)^2 := by rw [mul_assoc,scaled]
    _ ≤ K*(2*D)^2 := mul_le_mul_of_nonneg_left (by
      nlinarith [sq_abs (f x-∫ z, f z ∂μ),mul_nonneg (sub_nonneg.mpr centered)
        (add_nonneg (by linarith : 0 ≤ 2*D) (abs_nonneg (f x-∫ z, f z ∂μ)))]) hK
    _ = _ := mul_comm _ _

noncomputable def standardizedTrace (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    (i j : Axis) : LocalObservable g where
  value N p x U :=
    ((standard (wilsonLaw g (latticeSize N p) (s*Real.log ((scale N).val : ℝ)) haar)
      (fun V => ((plaquetteTrace g i j).value N p x V).re) U : ℝ) : ℂ)
  continuous N p x := by
    apply Complex.continuous_ofReal.comp
    exact ((Complex.continuous_re.comp ((plaquetteTrace g i j).continuous N p x)).sub continuous_const).div_const _
  invariant N p x t U := by
    unfold standard
    dsimp only
    rw [(plaquetteTrace g i j).invariant N p x t U]
  localSupport := by
    obtain ⟨stencil,hlocal⟩ := (plaquetteTrace g i j).localSupport
    refine ⟨stencil,?_⟩
    intro N p x
    dsimp only
    intro U V same
    unfold standard
    dsimp only
    rw [hlocal N p x U V same]

end W9061591.WilsonUV
