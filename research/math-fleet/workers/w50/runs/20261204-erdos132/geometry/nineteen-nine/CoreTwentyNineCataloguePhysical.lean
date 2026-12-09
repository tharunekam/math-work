import CoreTwentyNineCatalogueSupport
import SixCataloguePhysical

namespace Erdos132.CoreTwentyNineCataloguePhysical

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical
open Erdos132.CoreTwentyNineObserverEntries
open Erdos132.CoreTwentyNineCatalogueSupport

theorem locally_covered (ambient : Finset Plane) (covered : CoversAmbient ambient)
    (actual : Fin 6 → Fin 7) (contained : Contains ambient (joined actual)) :
    LocallyCovered actual := by
  intro omitted
  have result := SixCataloguePhysical.local_covered ambient covered (frame omitted)
    (localPattern omitted actual) (local_contains ambient omitted actual contained)
    (old_edges omitted actual)
  simpa only [observer_edges omitted actual] using result

theorem supported (ambient : Finset Plane) (covered : CoversAmbient ambient)
    (actual : Fin 6 → Fin 7) (contained : Contains ambient (joined actual)) :
    ∀ omitted, (Erdos132.CoreTwentyNineSupport.table omitted).Valid actual :=
  CoreTwentyNineCatalogueSupport.supported actual (locally_covered ambient covered actual contained)

end Erdos132.CoreTwentyNineCataloguePhysical

#print axioms Erdos132.CoreTwentyNineCataloguePhysical.locally_covered
#print axioms Erdos132.CoreTwentyNineCataloguePhysical.supported
