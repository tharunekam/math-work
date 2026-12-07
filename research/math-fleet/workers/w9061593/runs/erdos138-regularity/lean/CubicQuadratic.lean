import CubicFreezing

namespace E138Regularity.Cubic

open Polynomial E138Regularity.CubicFreezing

noncomputable def orbitPolynomial (A B u v : ℝ) : ℝ[X] :=
  C (A*u^2+B*u)*X^0 + C (2*A*u*v+B*v)*X^1 + C (A*v^2)*X^2

theorem orbit_degree (A B u v : ℝ) : (orbitPolynomial A B u v).natDegree ≤ 2 := by
  unfold orbitPolynomial
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_X_pow_le _ _).trans (by decide : 0 ≤ 2))
      ((natDegree_C_mul_X_pow_le _ _).trans (by decide : 1 ≤ 2))
  · exact natDegree_C_mul_X_pow_le _ _

theorem orbit_eval (A B u v t : ℝ) :
    (orbitPolynomial A B u v).eval t = A*(u+v*t)^2 + B*(u+v*t) := by
  simp [orbitPolynomial]
  ring

/-- Freezing after an affine restriction works for the actual two-term
quadratic phase of the cyclic inverse, including reversed affine indices. -/
theorem freeze_on_orbit (A B u v ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (N : ℕ)
    (scale : 2/ε ≤ (N:ℝ)^powerBudget 2) :
    Partition N fun b r m => (N:ℝ)^powerBudget 2 ≤ (m:ℝ) ∧
      ∃ w : ℂ, ‖w‖=1 ∧ ∀ j, j < m →
        ‖phase (A*(u+v*((b+j*r:ℕ):ℝ))^2+B*(u+v*((b+j*r:ℕ):ℝ))) - w‖ ≤ ε := by
  simpa only [orbit_eval] using
    freeze_quadratic (orbitPolynomial A B u v) (orbit_degree _ _ _ _) ε hε hε1 N scale

end E138Regularity.Cubic
