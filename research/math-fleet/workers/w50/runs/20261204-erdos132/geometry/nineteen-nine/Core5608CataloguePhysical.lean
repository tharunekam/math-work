import Core5608CatalogueSupport
import SixCataloguePhysical

namespace Erdos132.Core5608CataloguePhysical

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical
open Erdos132.Core5608ObserverEntries
open Erdos132.Core5608CatalogueSupport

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
    ∀ omitted, (Erdos132.Core5608Support.table omitted).Valid actual :=
  Core5608CatalogueSupport.supported actual (locally_covered ambient covered actual contained)

end Erdos132.Core5608CataloguePhysical

#print axioms Erdos132.Core5608CataloguePhysical.locally_covered
#print axioms Erdos132.Core5608CataloguePhysical.supported
