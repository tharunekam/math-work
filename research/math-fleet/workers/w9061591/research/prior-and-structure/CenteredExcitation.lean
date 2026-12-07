import SpectralExcitation

namespace MathFleet.YangMillsSpectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

/-- A nonzero endomorphism whose expectation in a normalized vacuum vanishes
forces the state space to contain a vector outside the vacuum line. The
operator is only required on the registered common domain. -/
theorem outside_vacuum_of_centered_operator {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (normalized : ‖T.fields.vacuum.val‖ = 1)
    (A : T.fields.domain →ₗ[ℂ] T.fields.domain) (active : A ≠ 0)
    (centered : inner ℂ T.fields.vacuum.val (A T.fields.vacuum).val = 0) :
    ∃ x : H.carrier, ¬ ∃ c : ℂ, c • T.fields.vacuum.val = x := by
  by_contra! line
  let v := T.fields.vacuum
  have vn : v.val ≠ 0 := by
    intro h
    change ‖v.val‖ = 1 at normalized
    simp [h] at normalized
  obtain ⟨c,hc⟩ := line (A v).val
  have zero_coeff : c * inner ℂ v.val v.val = 0 := by
    rw [← inner_smul_right, hc]
    exact centered
  have cz : c = 0 := (mul_eq_zero.mp zero_coeff).resolve_right (inner_self_ne_zero.mpr vn)
  have av : A v = 0 := by
    apply Subtype.ext
    simpa only [cz, zero_smul, ZeroMemClass.coe_zero] using hc.symm
  apply active
  ext w
  obtain ⟨d,hd⟩ := line w.val
  have same : d • v = w := Subtype.ext hd
  rw [← same, map_smul, av, smul_zero]
  rfl

/-- The algebraic nonzero trace label is an explicit sufficient condition
for the finite-excitation half of the mass-gap definition. -/
theorem excitation_of_centeredTrace_ne_zero {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (rec : T.Reconstructed) (tr : T.TraceTest)
    (active : T.centeredTrace ≠ 0) :
    ∃ x : T.H.carrier, (T.theory.energyMomentum.diagonal x).real positive ≠ 0 := by
  have label : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro zero
    apply active
    apply rec.injective 4
    simpa only [map_zero] using zero
  obtain ⟨f,hf⟩ := rec.faithful _ label
  obtain ⟨x,hx⟩ := outside_vacuum_of_centered_operator T.theory
    rec.wightman.w1.domain.normalizedVacuum _ hf (tr.centered f)
  exact ⟨x,excitation_of_not_vacuum_line T.theory rec.wightman.w0 x hx⟩

end MathFleet.YangMillsSpectral
