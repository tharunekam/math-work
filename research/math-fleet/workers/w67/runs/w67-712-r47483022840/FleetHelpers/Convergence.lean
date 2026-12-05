import FleetHelpers.MissingDensity
import Mathlib.Topology.Order.MonotoneConvergence

open Filter
open scoped Topology

namespace FleetHelpers.Erdos712

/-- Reuse the monotonicity argument of the prior verified existence result.
The infimum here witnesses existence only. The root asks for an explicit value. -/
theorem exists_density (k r : ℕ) : ∃ d : ℝ, HasDensity k r d := by
  let b (m : ℕ) : ℝ := edgeDensity (m + r) k r
  have hnonneg (m : ℕ) : 0 ≤ b m := by
    dsimp [b, edgeDensity]
    positivity
  have hbelow : BddBelow (Set.range b) := ⟨0, by
    rintro _ ⟨m, rfl⟩
    exact hnonneg m⟩
  refine ⟨⨅ m, b m, ?_⟩
  change Tendsto (fun n : ℕ => edgeDensity n k r) atTop (𝓝 _)
  rw [← tendsto_add_atTop_iff_nat r]
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun m => by
    simpa only [b, Nat.succ_add] using
      (edgeDensity_succ_le (k := k) (n := m + r) (r := r) (by omega))) hbelow

end FleetHelpers.Erdos712
