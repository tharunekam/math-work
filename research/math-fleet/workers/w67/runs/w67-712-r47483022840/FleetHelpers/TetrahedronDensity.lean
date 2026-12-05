import FleetHelpers.Convergence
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

theorem tetrahedron_limit_in_interval :
    ∃ d ∈ Set.Icc (5 / 9 : ℝ) (2 / 3), HasDensity 4 3 d := by
  obtain ⟨d, hd⟩ := exists_density 4 3
  exact ⟨d, ⟨five_ninths_le_tetrahedron_density hd, FleetHelpers.Codegree.limiting_density_le_two_thirds hd⟩, hd⟩

end FleetHelpers.Erdos712
