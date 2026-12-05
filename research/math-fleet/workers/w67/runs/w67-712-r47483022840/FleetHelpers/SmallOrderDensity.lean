import FleetHelpers.SmallOrders
import FleetHelpers.Convergence
import FleetHelpers.Tripartite

namespace FleetHelpers.Erdos712

theorem tetrahedron_density_le_nine_fourteenths {d : ℝ} (hd : HasDensity 4 3 d) :
    d ≤ 9 / 14 := by
  calc
    d ≤ edgeDensity 8 4 3 := density_le_finite (by decide : 3 ≤ 8) hd
    _ = 9 / 14 := by
      simp only [edgeDensity, FleetHelpers.SmallOrders.extremal_eight]
      norm_num [Nat.choose]

theorem tetrahedron_limit_in_small_order_interval :
    ∃ d ∈ Set.Icc (5 / 9 : ℝ) (9 / 14), HasDensity 4 3 d := by
  obtain ⟨d, hd⟩ := exists_density 4 3
  exact ⟨d, ⟨FleetHelpers.Tripartite.five_ninths_le_limit hd, tetrahedron_density_le_nine_fourteenths hd⟩, hd⟩

end FleetHelpers.Erdos712
