import CoreFourCatalogueSupport
import SixCataloguePhysical

namespace Erdos132.CoreFourCataloguePhysical

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical
open Erdos132.CoreFourObserverEntries
open Erdos132.CoreFourCatalogueSupport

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
    ∀ omitted, (Erdos132.CoreFourSupport.table omitted).Valid actual :=
  CoreFourCatalogueSupport.supported actual (locally_covered ambient covered actual contained)

end Erdos132.CoreFourCataloguePhysical

#print axioms Erdos132.CoreFourCataloguePhysical.locally_covered
#print axioms Erdos132.CoreFourCataloguePhysical.supported
