import ActiveFinite
import ActiveCoverage

namespace MO121687.FiniteGrid

theorem finite_of_cores
    (cores : ∀ g i, i<(recordsFor g).size → Active g i → CoreResult (recordAt g i)) :
    MO121687.Full.FiniteMiddleGrids :=
  finiteMiddle_of_active active_coverage cores

#print axioms finite_of_cores
end MO121687.FiniteGrid
