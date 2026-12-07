import SpectralSupport

namespace MathFleet.YangMillsSpectral
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

theorem projection_zero_iff_diagonal_real {A : Set Spacetime} (hm : MeasurableSet A) :
    E.projection A = 0 ↔ ∀ x : H.carrier, (E.diagonal x).real A = 0 := by
  constructor
  · intro hz x
    have h := E.diagonalIdentity hm x
    rw [hz] at h
    simpa using h
  · intro hz
    ext x
    have h := E.diagonalIdentity hm x
    rw [hz x] at h
    have hp : E.projection A (E.projection A x) = E.projection A x := by
      have he := congrArg (fun f : H.Operator => f x) (E.intersection hm hm)
      simpa using he
    have he : inner ℂ (E.projection A x) (E.projection A x) = 0 := by
      calc
        _ = inner ℂ x ((E.projection A).adjoint (E.projection A x)) :=
          ((E.projection A).adjoint_inner_right x (E.projection A x)).symm
        _ = inner ℂ x (E.projection A x) := by rw [E.selfAdjoint hm, hp]
        _ = 0 := by simpa using h.symm
    simpa using (inner_self_eq_zero.mp he)

theorem positiveFiniteMassGap_iff_diagonal {L : FieldLabels} (T : WightmanTheory H L) :
    PositiveFiniteMassGap T ↔
      (∃ gap : ℝ, 0 < gap ∧ ∀ x : H.carrier, (T.energyMomentum.diagonal x).real (band gap) = 0) ∧
      ∃ x : H.carrier, (T.energyMomentum.diagonal x).real positive ≠ 0 := by
  rw [positiveFiniteMassGap_iff]
  constructor
  · rintro ⟨⟨b,hb,hb0⟩,hp⟩
    refine ⟨⟨b,hb,(projection_zero_iff_diagonal_real _ (measurable_band b)).mp hb0⟩, ?_⟩
    by_contra! h
    exact hp ((projection_zero_iff_diagonal_real _ measurable_positive).mpr h)
  · rintro ⟨⟨b,hb,hb0⟩,x,hx⟩
    refine ⟨⟨b,hb,(projection_zero_iff_diagonal_real _ (measurable_band b)).mpr hb0⟩, ?_⟩
    intro h
    exact hx ((projection_zero_iff_diagonal_real _ measurable_positive).mp h x)

end MathFleet.YangMillsSpectral
