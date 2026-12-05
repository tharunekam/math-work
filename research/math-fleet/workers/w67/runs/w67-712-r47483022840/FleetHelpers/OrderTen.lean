import FleetHelpers.TenOrbit
import FleetHelpers.SixRegistered
import FleetHelpers.CyclicCounts
import FleetHelpers.SmallOrderDensity

namespace FleetHelpers

/-- No tetrahedron-free family on ten vertices has more than 75 triples:
any 76-edge family would extend the registered six-vertex seed along all
four forced links, but the last extension has no permitted class. -/
theorem extremal_ten_upper : Hypergraph.cliqueExtremalNumber 10 3 4 ≤ 75 := by
  refine TenDeletion.upper_of_registered_chain TenOrbit.represented ?_
    TenOrbit.represented_step TenOrbit.not_represented_ten
  intro H hu hf hsize
  obtain ⟨π, hπ⟩ := SixRegistered.classify_six H hu hf hsize
  exact ⟨LinkCases.CaseID.c0, rfl, π, hπ⟩

/-- The 75 triples of the cyclic construction attain this upper bound. -/
theorem extremal_ten : Hypergraph.cliqueExtremalNumber 10 3 4 = 75 :=
  le_antisymm extremal_ten_upper CyclicCounts.order_ten_lower

namespace Erdos712

/-- Comparison with the ten-vertex optimum gives a five-eighths density bound. -/
theorem tetrahedron_density_le_five_eighths {d : ℝ} (hd : HasDensity 4 3 d) : d ≤ 5 / 8 := by
  calc
    d ≤ edgeDensity 10 4 3 := density_le_finite (by decide : 3 ≤ 10) hd
    _ = 5 / 8 := by
      simp only [edgeDensity, FleetHelpers.extremal_ten]
      norm_num [Nat.choose]

theorem tetrahedron_limit_in_order_ten_interval :
    ∃ d ∈ Set.Icc (5 / 9 : ℝ) (5 / 8), HasDensity 4 3 d := by
  obtain ⟨d, hd⟩ := exists_density 4 3
  exact ⟨d, ⟨FleetHelpers.Tripartite.five_ninths_le_limit hd,
    tetrahedron_density_le_five_eighths hd⟩, hd⟩

end Erdos712
end FleetHelpers
