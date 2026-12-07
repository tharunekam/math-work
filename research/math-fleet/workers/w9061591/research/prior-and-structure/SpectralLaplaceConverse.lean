import SpectralLaplace

namespace MathFleet.YangMillsSpectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology

theorem laplace_at_zero (μ : Measure Spacetime) :
    positiveLaplace μ 0 = μ.real positive := by
  simp [positiveLaplace, setIntegral_const]

/-- A genuine empty spectral band provides the optimal mass prefactor and
the same rate at every nonnegative real time. -/
theorem laplace_upper_of_projection_band_zero {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) {d : ℝ} (null : E.projection (band d) = 0)
    (x : H.carrier) {t : ℝ} (ht : 0 ≤ t) :
    positiveLaplace (E.diagonal x) t ≤
      (E.diagonal x).real positive * Real.exp (-t*d) := by
  let μ := E.diagonal x
  have hz : μ.real (band d) = 0 :=
    (projection_zero_iff_diagonal_real E (measurable_band d)).mp null x
  have hzero : μ (band d) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  have hn : ∀ᵐ p ∂μ, p ∉ band d := by
    rw [ae_iff]
    simpa using hzero
  have hi := positiveLaplace_integrable μ ht
  have hu : ∀ᵐ p ∂μ.restrict positive, Real.exp (-t * time p) ≤ Real.exp (-t*d) := by
    filter_upwards [ae_restrict_mem (μ := μ) measurable_positive, ae_restrict_of_ae hn] with p hp hn'
    have hpd : d ≤ time p := le_of_not_gt (fun low => hn' ⟨hp,low⟩)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpd (neg_nonpos.mpr ht))
  have hup := integral_mono_ae hi (integrable_const (Real.exp (-t*d))) hu
  simpa only [positiveLaplace, setIntegral_const, smul_eq_mul] using hup

/-- This is an equivalence on the canonical Wightman theory. The prefactor
on the right is fixed by the unweighted positive-time spectral mass. -/
theorem positiveFiniteMassGap_iff_laplace {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) :
    PositiveFiniteMassGap T ↔
      (∃ d : ℝ, 0 < d ∧ ∀ x : H.carrier, ∀ t : ℝ, 0 ≤ t →
        positiveLaplace (T.energyMomentum.diagonal x) t ≤
          positiveLaplace (T.energyMomentum.diagonal x) 0 * Real.exp (-t*d)) ∧
      ∃ x : H.carrier, 0 < positiveLaplace (T.energyMomentum.diagonal x) 0 := by
  constructor
  · intro h
    obtain ⟨⟨d,hd,hn⟩,x,hx⟩ := (positiveFiniteMassGap_iff_diagonal T).mp h
    have hz := (projection_zero_iff_diagonal_real T.energyMomentum (measurable_band d)).mpr hn
    constructor
    · refine ⟨d,hd,fun y t ht => ?_⟩
      rw [laplace_at_zero]
      exact laplace_upper_of_projection_band_zero T.energyMomentum hz y ht
    · refine ⟨x,?_⟩
      rw [laplace_at_zero]
      exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
  · rintro ⟨⟨d,hd,upper⟩,x,hx⟩
    apply positiveFiniteMassGap_of_laplace_decay T hd
    · intro y
      exact ⟨positiveLaplace (T.energyMomentum.diagonal y) 0,
        Eventually.of_forall fun n => upper y n (Nat.cast_nonneg _)⟩
    · rw [laplace_at_zero] at hx
      exact ⟨x,hx.ne'⟩

end MathFleet.YangMillsSpectral
