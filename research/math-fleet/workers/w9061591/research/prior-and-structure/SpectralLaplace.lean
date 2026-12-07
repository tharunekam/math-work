import SpectralDiagonals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential decay of the positive spectral Laplace transform

The vacuum spectral atom is excluded before integration. An eventual bound on
integer times suffices. The prefactor and starting time may depend on the
state, while the rate in the projection theorem is common to all states.
-/

namespace MathFleet.YangMillsSpectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology

noncomputable def positiveLaplace (μ : Measure Spacetime) (t : ℝ) : ℝ :=
  ∫ p in positive, Real.exp (-t * time p) ∂μ

theorem positiveLaplace_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : Spacetime => Real.exp (-t * time p)) positive μ := by
  apply Integrable.of_mem_Icc 0 1
  · have hm : Measurable time := by unfold time; fun_prop
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aemeasurable
  · filter_upwards [ae_restrict_mem (μ := μ) measurable_positive] with p hp
    have he : 0 < time p := hp
    exact ⟨(Real.exp_pos _).le, (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith))⟩

theorem band_lower_laplace (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t*b) * μ.real (band b) ≤ positiveLaplace μ t := by
  have sub : band b ⊆ positive := fun _ h => h.1
  have hi := positiveLaplace_integrable μ ht
  calc
    _ ≤ ∫ p in band b, Real.exp (-t * time p) ∂μ := by
      apply setIntegral_ge_of_const_le_real (measurable_band b) (measure_ne_top _ _)
      · intro p hp
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp.2.le (neg_nonpos.mpr ht))
      · exact hi.mono_set sub
    _ ≤ _ := setIntegral_mono_set hi
      (Eventually.of_forall fun p => (Real.exp_pos _).le) (Eventually.of_forall fun _ hp => sub hp)

private theorem band_zero_of_decay_lt (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {b d C : ℝ} (hbd : b < d)
    (decay : ∀ᶠ n : ℕ in atTop, positiveLaplace μ n ≤ C * Real.exp (-(n:ℝ)*d)) :
    μ.real (band b) = 0 := by
  let A := μ.real (band b)
  have ha : 0 ≤ A := measureReal_nonneg
  change A = 0
  by_contra hn
  have hap : 0 < A := lt_of_le_of_ne ha (Ne.symm hn)
  have hgap : 0 < d-b := sub_pos.mpr hbd
  obtain ⟨N,hN⟩ := eventually_atTop.1 decay
  obtain ⟨k,hk⟩ := exists_nat_gt (C/(A*(d-b)))
  let n := max k N
  have hkn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.le_max_left k N)
  have hC : C < (n:ℝ)*(A*(d-b)) :=
    (div_lt_iff₀ (mul_pos hap hgap)).mp (hk.trans_le hkn)
  have lower := band_lower_laplace μ b (show 0 ≤ (n:ℝ) by positivity)
  have upper := hN n (Nat.le_max_right k N)
  have bounded : A * Real.exp ((n:ℝ)*(d-b)) ≤ C := by
    calc
      _ = (Real.exp (-(n:ℝ)*b)*A) * Real.exp ((n:ℝ)*d) := by
        rw [show (n:ℝ)*(d-b) = -(n:ℝ)*b + (n:ℝ)*d by ring, Real.exp_add]
        ring
      _ ≤ (C * Real.exp (-(n:ℝ)*d)) * Real.exp ((n:ℝ)*d) :=
        mul_le_mul_of_nonneg_right (lower.trans upper) (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add, show -(n:ℝ)*d + (n:ℝ)*d = 0 by ring,
        Real.exp_zero, mul_one]
  have linear := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)*(d-b))) ha).trans bounded
  nlinarith

theorem band_zero_of_laplace_decay (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {d C : ℝ}
    (decay : ∀ᶠ n : ℕ in atTop, positiveLaplace μ n ≤ C * Real.exp (-(n:ℝ)*d)) :
    μ.real (band d) = 0 := by
  let B : ℕ → Set Spacetime := fun n => band (d - 1 / ((n:ℝ)+1))
  have hz (n : ℕ) : μ (B n) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact band_zero_of_decay_lt μ (sub_lt_self _ (by positivity)) decay
  have cover : band d ⊆ ⋃ n, B n := by
    intro p hp
    have hpos : 0 < d-time p := sub_pos.mpr hp.2
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(d-time p))
    refine mem_iUnion.mpr ⟨n, hp.1, ?_⟩
    have hprod := (div_lt_iff₀ hpos).mp hn
    have hl : 1/((n:ℝ)+1) < d-time p := by
      apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      nlinarith
    change time p < d - 1/((n:ℝ)+1)
    linarith
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  exact measure_mono_null cover (measure_iUnion_null_iff.mpr hz)

theorem projection_band_zero_of_laplace_decay {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) {d : ℝ}
    (decay : ∀ x : H.carrier, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      positiveLaplace (E.diagonal x) n ≤ C * Real.exp (-(n:ℝ)*d)) :
    E.projection (band d) = 0 := by
  apply (projection_zero_iff_diagonal_real E (measurable_band d)).mpr
  intro x
  obtain ⟨C,hC⟩ := decay x
  exact band_zero_of_laplace_decay _ hC

theorem positiveFiniteMassGap_of_laplace_decay {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) {d : ℝ} (hd : 0 < d)
    (decay : ∀ x : H.carrier, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      positiveLaplace (T.energyMomentum.diagonal x) n ≤ C * Real.exp (-(n:ℝ)*d))
    (excitation : ∃ x : H.carrier, (T.energyMomentum.diagonal x).real positive ≠ 0) :
    PositiveFiniteMassGap T := by
  apply (positiveFiniteMassGap_iff_diagonal T).mpr
  refine ⟨⟨d, hd, ?_⟩, excitation⟩
  intro x
  obtain ⟨C,hC⟩ := decay x
  exact band_zero_of_laplace_decay _ hC

end MathFleet.YangMillsSpectral
