import W863Avoidance
import Mathlib.RingTheory.Ideal.Operations

/-! # Recover the registered hyperplane witness from a homogeneous ideal certificate -/

namespace W863PowerAvoidance

open OMA.S_wp_hodge_conjecture W863Avoidance
open scoped BigOperators

/-- The linear homogeneous polynomial associated with one hyperplane normal. -/
noncomputable def hyperplane {n : ℕ} (v : Fin (n+1) → ℂ) :
    MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

theorem eval_hyperplane {n : ℕ} (v z : Fin (n+1) → ℂ) :
    MvPolynomial.eval z (hyperplane v) = ∑ i, v i * z i := by
  simp [hyperplane]

/-- Avoidance descends through the nonzero scalar relating two representatives
of the same rank-one projective point. -/
theorem avoids_of_no_common_solution {n k : ℕ} (Y : Set (HSpace n))
    (P : Set (MvPolynomial (Fin (n+1)) ℂ)) (u : Coeffs n k → ℂ)
    (rep : ∀ x ∈ Y, ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ P, MvPolynomial.eval w p = 0)
    (no_common : ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (∀ p ∈ P, MvPolynomial.eval w p = 0) →
      ∃ j : Fin (k+1), (∑ i, u (j,i) * w i) ≠ 0) :
    Avoids Y u := by
  intro z hz hY
  obtain ⟨w, hw, heq, zero⟩ := rep _ hY
  obtain ⟨a, ha, hzw⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hz hw).mp heq.symm
  obtain ⟨j, hj⟩ := no_common w hw zero
  refine ⟨j, ?_⟩
  have scale : (∑ i, u (j,i) * z i) = a * ∑ i, u (j,i) * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hzw i]
    ring
  rw [scale]
  exact mul_ne_zero ha hj

/-- Coordinate-power membership in the equations-plus-hyperplanes ideal prevents
any nonzero common solution. The exponent may also be zero. -/
theorem avoids_of_coordinate_powers {n k : ℕ} (Y : Set (HSpace n))
    (P : Set (MvPolynomial (Fin (n+1)) ℂ)) (u : Coeffs n k → ℂ) (D : ℕ)
    (rep : ∀ x ∈ Y, ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
      ∀ p ∈ P, MvPolynomial.eval w p = 0)
    (powers : ∀ i : Fin (n+1), (MvPolynomial.X i)^D ∈
      Ideal.span (P ∪ Set.range (fun j : Fin (k+1) => hyperplane (fun a => u (j,a))))) :
    Avoids Y u := by
  apply avoids_of_no_common_solution Y P u rep
  intro w hw eqs
  by_contra! allzero
  let ev := (MvPolynomial.eval w : MvPolynomial (Fin (n+1)) ℂ →+* ℂ)
  have vanishes : Ideal.span (P ∪ Set.range (fun j : Fin (k+1) =>
      hyperplane (fun a => u (j,a)))) ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro p (hp | ⟨j, rfl⟩)
    · exact eqs p hp
    · change MvPolynomial.eval w (hyperplane (fun a => u (j,a))) = 0
      rw [eval_hyperplane]
      exact allzero j
  apply hw
  funext i
  have zero : ev ((MvPolynomial.X i)^D) = 0 := vanishes (powers i)
  have power : w i ^ D = 0 := by simpa [ev] using zero
  by_contra ne
  exact (pow_ne_zero D (show w i ≠ 0 from ne)) power

end W863PowerAvoidance
