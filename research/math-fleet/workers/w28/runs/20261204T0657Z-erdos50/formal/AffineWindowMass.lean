import Std

/-! A sequence-level affine-remainder obstruction for weighted masses of narrow windows.
    All hypotheses are stated explicitly. There are no prime-distribution assumptions here. -/

namespace MathFleet.W28
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- The mass between two endpoints is bounded by the affine term and a one-sided error
    at each endpoint; the other two one-sided error bounds are unnecessary. -/
theorem affine_window_mass_upper (F : R → R) (x d u v E : R)
    (upper : F v - F x - d * (v - x) ≤ E)
    (lower : -E ≤ F u - F x - d * (u - x)) :
    F v - F u ≤ d * (v - u) + 2 * E := by grind

/-- If intervals have recurring positive normalized mass while their normalized widths
    and normalized proposed error rates tend to zero, the endpoint residuals violate
    every proposed affine-error budget on arbitrarily late windows.

    For the totient application, `W n` represents `m_n * log m_n`, the two endpoints are
    `r_n - 3/m_n²`, `r_n + 1/m_n²`, and `rate n` bounds both `|endpoint - x|^s`.
    `width_small` and `rate_small` spell out only the upper-tail implications needed
    from `W n * (v n - u n) → 0` and `W n * rate n → 0` in the real application. -/
theorem affine_window_residual_violation (F : R → R) (x d c : R) (u v W rate : Nat → R)
    (weight : ∀ n, 0 ≤ W n)
    (mass : ∀ N : Nat, ∃ n, N ≤ n ∧ c ≤ W n * (F (v n) - F (u n)))
    (width_small : ∀ K : R, ∃ N : Nat, ∀ n, N ≤ n → K * (W n * (v n - u n)) < c)
    (rate_small : ∀ K : R, ∃ N : Nat, ∀ n, N ≤ n → K * (W n * rate n) < c)
    (C : R) (N : Nat) :
    ∃ n, N ≤ n ∧ (C * rate n < F (v n) - F x - d * (v n - x) ∨
                    F (u n) - F x - d * (u n - x) < -(C * rate n)) := by
  obtain ⟨nw, hw⟩ := width_small (2 * d)
  obtain ⟨nr, hr⟩ := rate_small (4 * C)
  obtain ⟨n, later, hm⟩ := mass (max N (max nw nr))
  have hw' := hw n (by omega)
  have hr' := hr n (by omega)
  refine ⟨n, by omega, ?_⟩
  apply Classical.byContradiction
  intro no
  have uv : F (v n) - F x - d * (v n - x) ≤ C * rate n := by grind
  have lu : -(C * rate n) ≤ F (u n) - F x - d * (u n - x) := by grind
  have endpoints := affine_window_mass_upper F x d (u n) (v n) (C * rate n) uv lu
  have normalized := OrderedRing.mul_le_mul_of_nonneg_left endpoints (weight n)
  grind

end MathFleet.W28
