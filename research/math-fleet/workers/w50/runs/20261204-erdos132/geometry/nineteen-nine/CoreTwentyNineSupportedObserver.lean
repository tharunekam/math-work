import CoreTwentyNineObserverEntries
import CoreTwentyNineSupport

namespace Erdos132.CoreTwentyNineSupportedObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.CoreTwentyNineObserverEntries
open scoped Classical

/-- A supported seventh site already contradicts a nine-site, seven-distance board. -/
theorem excludes (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (spokes : Fin 6 → Fin 7)
    (supported : ∀ omitted, (Erdos132.CoreTwentyNineSupport.table omitted).Valid spokes)
    (fresh : Erdos132.CoreTwentyNineSupport.Fresh spokes) :
    ¬ Contains board (joined spokes) := by
  intro actual
  obtain ⟨entry, equal⟩ := Erdos132.CoreTwentyNineSupport.covers spokes supported fresh
  apply entries_excluded board large few entry
  obtain ⟨p, x, injective, distinct, inside, measured⟩ := actual
  refine ⟨p, x, injective, distinct, inside, ?_⟩
  intro i j ordered
  rw [entry_agrees entry i j ordered]
  simpa only [equal] using measured i j ordered

theorem excludes_supported (board : Finset Plane) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (spokes : Fin 6 → Fin 7)
    (supported : ∀ omitted, (Erdos132.CoreTwentyNineSupport.table omitted).Valid spokes) :
    ¬ Contains board (joined spokes) :=
  excludes board large few spokes supported
    (Erdos132.CoreTwentyNineSupport.fresh_of_supported spokes supported)

end Erdos132.CoreTwentyNineSupportedObserver

#print axioms Erdos132.CoreTwentyNineSupportedObserver.excludes

#print axioms Erdos132.CoreTwentyNineSupportedObserver.excludes_supported
