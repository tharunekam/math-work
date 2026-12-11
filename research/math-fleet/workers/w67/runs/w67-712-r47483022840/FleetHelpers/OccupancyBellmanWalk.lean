import Mathlib

namespace FleetHelpers.OccupancyBellmanWalk

/-- The Bellman inequalities telescope along every finite packing path,
with no finiteness assumption on the state space itself. -/
theorem walk_loss_ge {σ ι : Type*} (step : σ → ι → σ)
    (L : σ → ℝ) (loss : ι → ℝ)
    (h : ∀ j i, L (step j i) ≤ L j + loss i)
    (xs : List ι) (j : σ) :
    L (xs.foldl step j) ≤ L j + (xs.map loss).sum := by
  induction xs generalizing j with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have h₁ := ih (step j i)
    have h₂ := h j i
    linarith

/-- A loss certificate yields the corresponding scaled real-score bound. -/
theorem score_bound (q W A L v : ℝ)
    (h : L ≤ q * W - A * v) :
    A * v ≤ q * W - L := by linarith

/-- Adding copies of a best-ratio block preserves the real loss. -/
theorem best_block_extension (q W A v m : ℝ) :
    (q + m*A)*W - A*(v + m*W) = q*W - A*v := by ring

/-- The algebraic identity underlying a one-unit concentration transfer,
before dividing out the common geometric-series denominator. -/
theorem concentration_cross (x : ℚ) (a b : ℕ) :
    (1-x^(a+1))*(1-x^(b+1)) -
      (1-x^a)*(1-x^(b+2)) =
      (1-x)*(x^a-x^(b+1)) := by
  rw [show b+2=(b+1)+1 by omega, pow_succ x (b+1), pow_succ x a]
  ring

end FleetHelpers.OccupancyBellmanWalk
