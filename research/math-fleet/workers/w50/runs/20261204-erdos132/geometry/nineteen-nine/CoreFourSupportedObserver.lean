import CoreFourObserverEntries
import CoreFourSupport

namespace Erdos132.CoreFourSupportedObserver

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.CoreFourObserverEntries

theorem profile (spokes : Fin 6 → Fin 7)
    (supported : ∀ omitted, (Erdos132.CoreFourSupport.table omitted).Valid spokes)
    (actual : Realizable (joined spokes)) :
    ∃ selected : Fin 6, spokes = generic selected := by
  obtain ⟨entry, equal⟩ := Erdos132.CoreFourSupport.covers_supported spokes supported
  have realization : Realizable (entries entry) := by
    obtain ⟨p, x, injective, distinct, measured⟩ := actual
    refine ⟨p, x, injective, distinct, ?_⟩
    intro i j ordered
    rw [entry_agrees entry i j ordered]
    simpa only [equal] using measured i j ordered
  obtain ⟨selected, recognized⟩ := physical_profile entry realization
  exact ⟨selected, equal.trans recognized⟩

end Erdos132.CoreFourSupportedObserver

#print axioms Erdos132.CoreFourSupportedObserver.profile
