import CoreTwentyNineCataloguePhysical
import CoreTwentyNineSupportedObserver
import PhysicalOnePointExtension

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


def sixCore : Erdos132.PatternRestriction.Colouring 6 6 :=
  Erdos132.ReflectedPattern.colour 0x4d85c651000

private theorem extension_agrees (spokes : Fin 6 → Fin 7) :
    ∀ i j : Fin 7, i < j →
      PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 6 ≤ 7)
        sixCore spokes i j = joined spokes i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;>
    first | omega | rfl

/-- The six-site core itself is excluded in the specified nine-site setting. -/
theorem excludes_core (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (large : 9 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ¬ Contains board sixCore := by
  intro actual
  obtain ⟨spokes, extended⟩ := PhysicalOnePointExtension.exists_extension
    (by decide : 0 < 7) (by decide : 6 ≤ 7) board sixCore (by omega) few actual
  apply excludes ambient board subset covered large few spokes
  obtain ⟨p, x, distinct_sites, distinct_values, inside, measured⟩ := extended
  refine ⟨p, x, distinct_sites, distinct_values, inside, ?_⟩
  intro i j ordered
  rw [← extension_agrees spokes i j ordered]
  exact measured i j ordered

end Erdos132.CoreTwentyNineCatalogueObserver

#print axioms Erdos132.CoreTwentyNineCatalogueObserver.excludes

#print axioms Erdos132.CoreTwentyNineCatalogueObserver.excludes_core
