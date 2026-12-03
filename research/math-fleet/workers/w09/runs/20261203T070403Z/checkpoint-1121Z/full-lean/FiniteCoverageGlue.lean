import FiniteGridAssembly
import FiniteCoverage

namespace MO121687.FiniteGrid
open MO121687.Full

/-- All finite interval coverage and likelihood-ratio obligations are discharged;
the remaining array assertions concern only the reference gaps and endpoints. -/
theorem root_from_cores (ends : ∀ n, 5≤n → n<40 → Endpoint n)
    (cores : ∀ g i, i<(recordsFor g).size → CoreResult (recordAt g i))
    (generic : GenericMiddle) :
    OMA.R_mo_121687_R1.RootStatement :=
  root_from_reference_data ends complete_coverage cores generic

#print axioms root_from_cores
end MO121687.FiniteGrid
