import SpectralDiagonals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Positive spectral weight from a state outside the vacuum line

This uses W0's spectral representation, forward-cone condition and vacuum
uniqueness. It produces a nonzero positive-energy diagonal as soon as an
actual Hilbert-space vector outside the vacuum line is available.
-/

namespace MathFleet.YangMillsSpectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter

private theorem forward_measurable : MeasurableSet forwardCone := by
  have hs : Continuous spatial := by
    unfold spatial
    exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => PiLp.continuous_apply _ _ i.castSucc)
  have ht : Continuous time := by unfold time; fun_prop
  exact measurableSet_le hs.norm.measurable ht.measurable

private theorem cone_zero_of_nonpositive {p : Spacetime} (hc : p ∈ forwardCone)
    (hp : p ∉ positive) : p = 0 := by
  have ht : time p ≤ 0 := le_of_not_gt hp
  have hn : ‖spatial p‖ ≤ time p := hc
  have htime : time p = 0 := le_antisymm ht ((norm_nonneg _).trans hn)
  have hspace : spatial p = 0 := norm_eq_zero.mp (le_antisymm (hn.trans ht) (norm_nonneg _))
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact htime
  · have h := congrArg (fun x : Space => x j) hspace
    exact h

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

theorem concentrated_at_origin_of_no_positive (w0 : T.W0) (x : H.carrier)
    (null : (T.energyMomentum.diagonal x).real positive = 0) :
    ∀ᵐ p ∂T.energyMomentum.diagonal x, p = 0 := by
  let μ := T.energyMomentum.diagonal x
  have hcone := (projection_zero_iff_diagonal_real T.energyMomentum
    forward_measurable.compl).mp w0.positiveEnergy x
  have hcompl : μ forwardConeᶜ = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hcone
  have hzero : μ positive = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp null
  have hc : ∀ᵐ p ∂μ, p ∈ forwardCone := by
    rw [ae_iff]
    exact hcompl
  have hp : ∀ᵐ p ∂μ, p ∉ positive := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hc,hp] with p hc' hp'
  exact cone_zero_of_nonpositive hc' hp'

theorem fixed_of_no_positive (w0 : T.W0) (x : H.carrier)
    (null : (T.energyMomentum.diagonal x).real positive = 0) (a : Spacetime) :
    T.translations.operator a x = x := by
  have concentrated := concentrated_at_origin_of_no_positive T w0 x null
  have constant : charFun (T.energyMomentum.diagonal x) a =
      charFun (T.energyMomentum.diagonal x) 0 := by
    rw [charFun_apply, charFun_apply]
    apply integral_congr_ae
    filter_upwards [concentrated] with p hp
    simp [hp]
  rw [w0.spectralRepresentation x a, w0.spectralRepresentation x 0,
    T.translations.identity] at constant
  have coeff : inner ℂ x (T.translations.operator a x) = inner ℂ x x := constant
  have hnorm : ‖x - T.translations.operator a x‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ _ _ _ _ _, coeff, T.translations.unitary, inner_self_eq_norm_sq]
    ring
  have he : x - T.translations.operator a x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact (sub_eq_zero.mp he).symm

theorem excitation_of_moving_state (w0 : T.W0) (x : H.carrier) (a : Spacetime)
    (moved : T.translations.operator a x ≠ x) :
    (T.energyMomentum.diagonal x).real positive ≠ 0 :=
  fun null => moved (fixed_of_no_positive T w0 x null a)

theorem excitation_of_not_vacuum_line (w0 : T.W0) (x : H.carrier)
    (independent : ¬ ∃ c : ℂ, c • T.fields.vacuum.val = x) :
    (T.energyMomentum.diagonal x).real positive ≠ 0 := by
  intro null
  exact independent (w0.uniqueVacuum x (fixed_of_no_positive T w0 x null))

end MathFleet.YangMillsSpectral
