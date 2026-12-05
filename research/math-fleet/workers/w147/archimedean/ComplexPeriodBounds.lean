import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BSDResearch.ComplexPeriod

open WeierstrassCurve Polynomial

/-- The complex-plane analogue of the factorization used by the Tau Ceti
contributors in RealPeriod/Basic.lean (Apache-2.0). -/
theorem three_roots (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z : ℂ,
      W.Ψ₂Sq.eval z = 4 * (z - a) * (z - b) * (z - c) := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by norm_num [twoTorsionPolynomial]
  obtain ⟨a, b, c, hroots⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).mp (IsAlgClosed.splits _)
  have hd := Cubic.discr_eq_prod_three_roots ha hroots
  have hne : (RingHom.id ℂ) W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr (by norm_num))
  rw [hd] at hne
  have hp := (pow_ne_zero_iff (n := 2) (by norm_num)).mp hne
  simp only [mul_ne_zero_iff, sub_ne_zero] at hp
  obtain ⟨⟨⟨_, hab⟩, hac⟩, hbc⟩ := hp
  refine ⟨a, b, c, hab, hac, hbc, fun z ↦ ?_⟩
  have hz := congrArg (Polynomial.eval z) (Cubic.eq_prod_three_roots ha hroots)
  rw [Ψ₂Sq_eq]
  simpa [Cubic.map_toPoly, twoTorsionPolynomial] using hz

/-- Outside twice the largest root radius, the absolute density has inverse-cubic decay. -/
theorem tail_density_bounds (a b c z : ℂ) (hz : 0 < ‖z‖)
    (ha : 2 * ‖a‖ ≤ ‖z‖) (hb : 2 * ‖b‖ ≤ ‖z‖) (hc : 2 * ‖c‖ ≤ ‖z‖) :
    8 / (27 * ‖z‖ ^ 3) ≤ (‖z - a‖ * ‖z - b‖ * ‖z - c‖)⁻¹ ∧
      (‖z - a‖ * ‖z - b‖ * ‖z - c‖)⁻¹ ≤ 8 / ‖z‖ ^ 3 := by
  have distBounds (w : ℂ) (hw : 2 * ‖w‖ ≤ ‖z‖) :
      ‖z‖ / 2 ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ 3 * ‖z‖ / 2 := by
    constructor
    · linarith [norm_sub_norm_le z w]
    · linarith [norm_sub_le z w]
  obtain ⟨al, au⟩ := distBounds a ha
  obtain ⟨bl, bu⟩ := distBounds b hb
  obtain ⟨cl, cu⟩ := distBounds c hc
  have lo : (‖z‖ / 2) ^ 3 ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := by
    rw [pow_succ, pow_two]
    gcongr <;> assumption
  have up : ‖z - a‖ * ‖z - b‖ * ‖z - c‖ ≤ (3 * ‖z‖ / 2) ^ 3 := by
    rw [pow_succ, pow_two]
    gcongr <;> assumption
  have hprod : 0 < ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := lt_of_lt_of_le (by positivity) lo
  constructor
  · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hprod]
    nlinarith [up]
  · rw [inv_eq_one_div, div_le_div_iff₀ hprod (by positivity)]
    nlinarith [lo]

/-- On a disk of radius δ about a, the two other root distances are bounded
below by δ whenever the root separations from a are at least 2δ. -/
theorem near_root_bound (a b c z : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hab : 2 * δ ≤ ‖a - b‖) (hac : 2 * δ ≤ ‖a - c‖)
    (hz : ‖z - a‖ ≤ δ) :
    (‖z - a‖ * ‖z - b‖ * ‖z - c‖)⁻¹ ≤ (δ ^ 2 * ‖z - a‖)⁻¹ := by
  by_cases hza : z = a
  · simp [hza]
  have sep (w : ℂ) (hw : 2 * δ ≤ ‖a - w‖) : δ ≤ ‖z - w‖ := by
    have h := dist_triangle a z w
    rw [dist_comm a z] at h
    simp only [dist_eq_norm] at h
    linarith
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  apply inv_anti₀ (mul_pos (pow_pos hδ _) hpos)
  calc
    δ ^ 2 * ‖z - a‖ = ‖z - a‖ * δ * δ := by ring
    _ ≤ ‖z - a‖ * ‖z - b‖ * ‖z - c‖ := by gcongr <;> first | exact sep b hab | exact sep c hac

end BSDResearch.ComplexPeriod

#print axioms BSDResearch.ComplexPeriod.three_roots
#print axioms BSDResearch.ComplexPeriod.tail_density_bounds
#print axioms BSDResearch.ComplexPeriod.near_root_bound
