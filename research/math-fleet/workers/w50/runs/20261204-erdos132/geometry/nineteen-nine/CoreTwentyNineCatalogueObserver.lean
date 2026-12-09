import CoreTwentyNineCataloguePhysical
import CoreTwentyNineSupportedObserver

namespace Erdos132.CoreTwentyNineCatalogueObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical Erdos132.CoreTwentyNineObserverEntries
open scoped Classical

theorem excludes (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (spokes : Fin 6 → Fin 7) : ¬ Contains board (joined spokes) := by
  intro actual
  have support := CoreTwentyNineCataloguePhysical.supported ambient covered spokes
    (monotone subset actual)
  exact CoreTwentyNineSupportedObserver.excludes_supported board large few spokes support actual

end Erdos132.CoreTwentyNineCatalogueObserver

#print axioms Erdos132.CoreTwentyNineCatalogueObserver.excludes
