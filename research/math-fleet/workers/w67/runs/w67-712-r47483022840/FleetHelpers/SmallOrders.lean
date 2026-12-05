import FleetHelpers.Deletion
import FleetHelpers.OneMore
import FleetHelpers.SevenHypergraph
import FleetHelpers.SmallFamilies

namespace FleetHelpers.SmallOrders

theorem extremal_six : Hypergraph.cliqueExtremalNumber 6 3 4 = 14 := by
  have hdel : Hypergraph.cliqueExtremalNumber 6 3 4 * 3 ≤ 6 * Hypergraph.cliqueExtremalNumber 5 3 4 :=
    FleetHelpers.Deletion.deletion_count 5 3 4 (by decide)
  have hfive := FleetHelpers.cliqueExtremalNumber_five_three_four
  exact le_antisymm (by omega) FleetHelpers.SmallFamilies.order6_lower

theorem extremal_eight : Hypergraph.cliqueExtremalNumber 8 3 4 = 36 :=
  le_antisymm (FleetHelpers.Deletion.upper_eight_of_seven FleetHelpers.SevenHypergraph.extremal_seven_le)
    FleetHelpers.SmallFamilies.order8_lower

theorem extremal_nine : Hypergraph.cliqueExtremalNumber 9 3 4 = 54 :=
  le_antisymm (FleetHelpers.Deletion.upper_nine_of_eight (le_of_eq extremal_eight))
    FleetHelpers.SmallFamilies.order9_lower

end FleetHelpers.SmallOrders
