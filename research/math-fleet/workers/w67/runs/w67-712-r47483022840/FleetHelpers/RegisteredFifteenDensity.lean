import FleetHelpers.RoundedFifteenDensity
import FleetHelpers.RegisteredOrdersThirteenToFifteen
import FleetHelpers.Tripartite

namespace FleetHelpers.RegisteredOrdersThirteenToFifteen

open FleetHelpers.OrderThirteenAssembly FleetHelpers.PredecessorRosters12 FleetHelpers.Erdos712

/-- The registered order-twelve coverage hypotheses imply the indicated
tetrahedron density interval via the exact order-fifteen result. -/
theorem density_interval_of_twelve_levels (a : CoversLevel (n := 12) 134 r134)
    (b : CoversLevel (n := 12) 135 r135) (c : CoversLevel (n := 12) 136 r136) :
    ∃ d ∈ Set.Icc (5/9 : ℝ) (3/5), HasDensity 4 3 d := by
  obtain ⟨d,hd⟩ := exists_density 4 3
  have size := (of_order_twelve_levels a b c).2.2
  exact ⟨d,⟨Tripartite.five_ninths_le_limit hd,
    RoundedFifteen.density_le_three_fifths size.le hd⟩,hd⟩

#print axioms density_interval_of_twelve_levels
end FleetHelpers.RegisteredOrdersThirteenToFifteen
