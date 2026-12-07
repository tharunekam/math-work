import CubicDensityCap
import CubicQuadratic
import CubicPhaseEstimate

namespace E138Regularity.Cubic

open Finset E138Regularity E138Regularity.CubicFreezing

theorem balanced_one_bound (χ : ℕ → Fin 2) (M t : ℕ) :
    |balanced χ M t| ≤ 1 := by
  have h0 := density_nonneg χ M
  have h1 := density_le_one χ M
  unfold balanced
  split
  · split <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp

/-- The full norm and signed first moment on an actual clipped quadratic
orbit satisfy the shortfall forced by absence of a density increment. -/
theorem bounded_quadratic_run {M N : ℕ} (χ : ℕ → Fin 2) {θ X ε : ℝ}
    (hθ : 0 < θ) (half : θ ≤ 1/2) (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X)
    (noWindow : ¬ ∃ V : Window M, θ*X ≤ (V.len:ℝ) ∧
      density χ M+θ ≤ density (V.colour χ) V.len)
    {x d : ℤ} (hd : d ≠ 0)
    (fit : ∀ t : ℕ, t < N → 1 ≤ x+(t:ℤ)*d ∧ x+(t:ℤ)*d ≤ M)
    (A B u v : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (suff : 2/ε ≤ (N:ℝ)^powerBudget 2) (long : X ≤ (N:ℝ)^powerBudget 2) :
    let f (t : ℕ) := balanced χ M ((x+(t:ℤ)*d).toNat)
    let z (t : ℕ) := phase (A*(u+v*(t:ℝ))^2 + B*(u+v*(t:ℝ)))
    ‖∑ t ∈ range N, (f t:ℂ)*z t‖ + ∑ t ∈ range N, f t ≤ (8*θ+ε)*(N:ℝ) := by
  intro f z
  have frozen := freeze_on_orbit A B u v ε hε hε1 N suff
  have cap (b r m : ℕ) (hr : 0 < r) (hm : 0 < m)
      (inRange : ∀ j < m, b+j*r < N) (length : (N:ℝ)^powerBudget 2 ≤ (m:ℝ)) :
      (∑ j ∈ range m, f (b+j*r)) ≤ 4*θ*(m:ℝ) := by
    let x' := x+(b:ℤ)*d
    let d' := (r:ℤ)*d
    have nonzero : d' ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hd
    have eval (j : ℕ) : x'+(j:ℤ)*d'=x+((b+j*r:ℕ):ℤ)*d := by
      dsimp [x',d']
      push_cast
      ring
    have e := signed_run_cap χ hθ half hX reserve noWindow nonzero hm
      (fun j hj => (eval j).symm ▸ fit _ (inRange j hj)) (long.trans length)
    simpa only [eval] using e
  have estimate := bound_frozen_piece f z N ((N:ℝ)^powerBudget 2) (4*θ) ε
    (by positivity) (fun t _ => balanced_one_bound χ M _) frozen cap
  convert estimate using 1 <;> ring

end E138Regularity.Cubic
