import Core5608CataloguePhysical
import Core5608SupportedObserver
import PhysicalOnePointExtension

namespace Erdos132.Core5608CatalogueObserver

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical Erdos132.Core5608ObserverEntries
open scoped Classical

theorem excludes (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (spokes : Fin 6 → Fin 7) :
    ¬ Contains board (joined spokes) := by
  intro actual
  have support := Core5608CataloguePhysical.supported ambient covered spokes
    (monotone subset actual)
  exact Core5608SupportedObserver.excludes board spokes support actual

def sixCore : Erdos132.PatternRestriction.Colouring 6 6 :=
  Erdos132.ReflectedPattern.colour 0xd589a6d1248

private theorem extension_agrees (spokes : Fin 6 → Fin 7) :
    ∀ i j : Fin 7, i < j →
      PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 6 ≤ 7)
        sixCore spokes i j = joined spokes i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;>
    first | omega | rfl

theorem excludes_core (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (large : 7 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7) :
    ¬ Contains board sixCore := by
  intro actual
  obtain ⟨spokes, extended⟩ := PhysicalOnePointExtension.exists_extension
    (by decide : 0 < 7) (by decide : 6 ≤ 7) board sixCore (by omega) few actual
  apply excludes ambient board subset covered spokes
  obtain ⟨p, x, distinct_sites, distinct_values, inside, measured⟩ := extended
  refine ⟨p, x, distinct_sites, distinct_values, inside, ?_⟩
  intro i j ordered
  rw [← extension_agrees spokes i j ordered]
  exact measured i j ordered

end Erdos132.Core5608CatalogueObserver

#print axioms Erdos132.Core5608CatalogueObserver.excludes
#print axioms Erdos132.Core5608CatalogueObserver.excludes_core
