import GhostBoardSections
import GhostAverage
import GhostLimit

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardLimit

open WastlundGhostBoardSections WastlundGhostBoardMoments WastlundGhostTiltMoment
open WastlundExponentialBoard WastlundGhostVolume WastlundGhostDisintegration

variable {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Strata (m n : ℕ) (ι : Type*) := (S : Finset ι) → Board m n × (S → ℝ) → ℂ

def current (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (h : ℝ) (a : Board m n) : ℂ :=
  (h^d)⁻¹ • ∫ x, Y (a,x) ∂law ι h

def cubeSum (d : ℕ) (V : Strata m n ι) (a : Board m n) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) (boardTotal a), V S (a,v)

def errorConstant (ι : Type*) [Fintype ι] (d : ℕ) : ℝ :=
  (Fintype.card ι : ℝ) * ((Fintype.card ι).choose d : ℝ) +
  ((Fintype.card ι).choose (d+1) : ℝ)

theorem measurableCurrent (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y)
    {h : ℝ} (hh : 0 < h) : Measurable (current d Y h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  exact (continuous_const_smul ((h^d)⁻¹ : ℝ)).measurable.comp
    hY.stronglyMeasurable.integral_prod_right'.measurable

theorem measurableCubeSum (d : ℕ) (V : Strata m n ι) (hV : ∀ S, Measurable (V S)) :
    Measurable (cubeSum d V) :=
  Finset.measurable_sum _ fun S _ => measurableCubeIntegral (measurableTotal m n) (V S) (hV S)

theorem integrableCubeSum (d : ℕ) {t : ℝ} (ht : t < 1) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a)) :
    Integrable (cubeSum d V) (boardLaw m n) := by
  apply integrable_finsetSum
  intro S _
  apply (tilted_abs_pow_integrable m n (Fintype.card S) ht).mono'
    (measurableCubeIntegral (measurableTotal m n) (V S) (hV S)).aestronglyMeasurable
  filter_upwards [hb, ae_total_nonnegative m n] with a ha hn
  simpa only [abs_of_nonneg hn, mul_comm] using
    cubeNorm hn (fun v : S → ℝ => V S (a,v)) (ha S)

theorem normalize (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι)
    (h D : ℝ) (a : Board m n) :
    (h^d)⁻¹ • (∫ x, D⁻¹ • Y (a,x) ∂law ι h) -
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ v in cube (↥S) (boardTotal a), D⁻¹ • V S (a,v)) =
      D⁻¹ • (current d Y h a - cubeSum d V a) := by
  simp only [current, cubeSum, integral_smul, smul_sub, Finset.smul_sum]
  rw [smul_comm ((h^d)⁻¹) (D⁻¹)]

/-- The fixed-board estimates from either matching statistic use the same tilt normalization. -/
def ConditionalEstimate (d : ℕ) (t h : ℝ)
    (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι) : Prop :=
  ∀ᵐ a ∂boardLaw m n,
    let D := Real.exp (t * boardTotal a)
    ‖(h^d)⁻¹ • (∫ x, D⁻¹ • Y (a,x) ∂law ι h) -
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ v in cube (↥S) (boardTotal a), D⁻¹ • V S (a,v))‖ ≤
        h * boardTotal a ^ (d+1) * errorConstant ι d

theorem pointError (d : ℕ) (t h : ℝ) (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι)
    (hp : ConditionalEstimate d t h Y V) :
    ∀ᵐ a ∂boardLaw m n, ‖current d Y h a - cubeSum d V a‖ ≤
        (h * errorConstant ι d) * (|boardTotal a|^(d+1) * Real.exp (t * boardTotal a)) := by
  filter_upwards [hp, ae_total_nonnegative m n] with a ha hn
  dsimp only at ha
  rw [normalize, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))] at ha
  have he := mul_le_mul_of_nonneg_left ha (Real.exp_nonneg (t * boardTotal a))
  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at he
  calc
    _ ≤ _ := he
    _ = _ := by rw [abs_of_nonneg hn]; ring

/-- Averaging the quantitative expansion preserves its linear order in the rate. -/
theorem averageError (d : ℕ) {t h : ℝ} (ht : t < 1) (hh : 0 < h)
    (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a))
    (hp : ConditionalEstimate d t h Y V) :
    ‖(∫ a, current d Y h a ∂boardLaw m n) - (∫ a, cubeSum d V a ∂boardLaw m n)‖ ≤
      h * (errorConstant ι d *
        ∫ a, |boardTotal a| ^ (d+1) * Real.exp (t * boardTotal a) ∂boardLaw m n) := by
  have he := pointError d t h Y V hp
  have hi := (tilted_abs_pow_integrable m n (d+1) ht).const_mul (h * errorConstant ι d)
  have hD : Integrable (fun a => current d Y h a - cubeSum d V a) (boardLaw m n) :=
    hi.mono' ((measurableCurrent d Y hY hh).sub (measurableCubeSum d V hV)).aestronglyMeasurable he
  have hL := integrableCubeSum d ht V hV hb
  have hA : Integrable (current d Y h) (boardLaw m n) := by
    apply (hD.add hL).congr
    exact Filter.Eventually.of_forall fun a => sub_add_cancel (current d Y h a) (cubeSum d V a)
  rw [← integral_sub hA hL]
  calc
    _ ≤ ∫ a, (h * errorConstant ι d) *
        (|boardTotal a|^(d+1) * Real.exp (t * boardTotal a)) ∂boardLaw m n :=
      norm_integral_le_of_norm_le hi he
    _ = _ := by rw [integral_const_mul]; ring

theorem averagedLimit (d : ℕ) {t : ℝ} (ht : t < 1)
    (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a))
    (hp : ∀ h, 0 < h → ConditionalEstimate d t h Y V) :
    Tendsto (fun h => ∫ a, current d Y h a ∂boardLaw m n) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, cubeSum d V a ∂boardLaw m n)) :=
  WastlundGhostAverage.rightLimit _ _ _ fun h hh => averageError d ht hh Y hY V hV hb (hp h hh)

end WastlundGhostBoardLimit
