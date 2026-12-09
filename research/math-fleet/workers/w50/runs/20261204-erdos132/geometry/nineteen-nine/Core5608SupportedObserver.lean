import Core5608ObserverEntries
import Core5608Support

namespace Erdos132.Core5608SupportedObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.Core5608ObserverEntries

theorem excludes (board : Finset Plane) (spokes : Fin 6 → Fin 7)
    (supported : ∀ omitted, (Erdos132.Core5608Support.table omitted).Valid spokes) :
    ¬ Contains board (joined spokes) := by
  intro actual
  obtain ⟨entry, equal⟩ := Erdos132.Core5608Support.covers_supported spokes supported
  apply entries_excluded board entry
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  refine ⟨p, x, injective, distinct, inside, ?_⟩
  intro i j ordered
  rw [entry_agrees entry i j ordered]
  simpa only [equal] using measured i j ordered

end Erdos132.Core5608SupportedObserver

#print axioms Erdos132.Core5608SupportedObserver.excludes
