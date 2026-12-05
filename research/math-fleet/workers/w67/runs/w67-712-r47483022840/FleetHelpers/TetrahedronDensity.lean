import FleetHelpers.MissingDensity
import FleetHelpers.Tripartite
import FleetHelpers.CodegreeSum

open Filter
open scoped Topology

namespace FleetHelpers.Erdos712

/-- The 15 admissible three-colour patterns give a lower bound for every possible limit. -/
theorem five_ninths_le_tetrahedron_density {d : ℝ} (hd : HasDensity 4 3 d) :
    5 / 9 ≤ d := by
  apply le_density_of_finite_counts hd
  apply Filter.Eventually.of_forall
  intro n
  have h : 5 * (n.choose 3 : ℝ) ≤
      9 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast FleetHelpers.Tripartite.five_ninths_finite n
  linarith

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

theorem tetrahedron_limit_in_interval :
    ∃ d ∈ Set.Icc (5 / 9 : ℝ) (2 / 3), HasDensity 4 3 d := by
  obtain ⟨d, hd⟩ := exists_density 4 3
  exact ⟨d, ⟨five_ninths_le_tetrahedron_density hd, FleetHelpers.Codegree.limiting_density_le_two_thirds hd⟩, hd⟩

end FleetHelpers.Erdos712
