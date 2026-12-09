import CoreFourCataloguePhysical
import CoreFourSupportedPair
import PhysicalOnePointExtension

namespace Erdos132.CoreFourCataloguePair

open Erdos132.PlanarGram Erdos132.PhysicalCatalogueTransport
open Erdos132.SixCataloguePhysical Erdos132.CoreFourSupportedPair
open scoped Classical

theorem excludes (ambient : Finset Plane) (covered : CoversAmbient ambient)
    (left right : Fin 6 → Fin 7) (rank : Fin 7)
    (p : Fin 8 → Plane) (injective : Function.Injective p)
    (inside : ∀ i, p i ∈ ambient)
    (x : Fin 7 → ℝ) (distinct : Function.Injective x)
    (measured : ∀ i j, i < j →
      sqDist (p i) (p j) = x (joinedTwo left right rank i j))
    (large : ∀ omitted : Fin 8,
      7 ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card) : False := by
  have actual : Contains ambient (joinedTwo left right rank) :=
    ⟨p, x, injective, distinct, inside, measured⟩
  obtain ⟨first_actual, second_actual⟩ := contains_observers left right rank actual
  exact CoreFourSupportedPair.excludes left right rank p injective x distinct measured
    (CoreFourCataloguePhysical.supported ambient covered left first_actual)
    (CoreFourCataloguePhysical.supported ambient covered right second_actual) large


def sixCore : Erdos132.PatternRestriction.Colouring 6 6 :=
  Erdos132.ReflectedPattern.colour 0x14c680088000

private theorem double_extension_agrees (left : Fin 6 → Fin 7) (second : Fin 7 → Fin 7) :
    ∀ i j : Fin 8, i < j →
      PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 7 ≤ 7)
        (PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 6 ≤ 7)
          sixCore left) second i j =
        joinedTwo left (fun k => second k.castSucc) (second 6) i j := by
  intro i j ordered
  fin_cases i <;> fin_cases j <;>
    first | omega | rfl

/-- Two successive ambient extensions turn the generic-pair obstruction
into an exclusion of the six-site core. -/
theorem excludes_core (ambient board : Finset Plane) (subset : board ⊆ ambient)
    (covered : CoversAmbient ambient) (large : 8 ≤ board.card)
    (few : (board.offDiag.image (fun pair => dist pair.1 pair.2)).card ≤ 7)
    (seven : ∀ small : Finset Plane, small ⊆ board → small.card = 7 →
      7 ≤ (small.offDiag.image (fun pair => dist pair.1 pair.2)).card) :
    ¬ Contains board sixCore := by
  intro actual
  obtain ⟨left, first_actual⟩ := PhysicalOnePointExtension.exists_extension
    (by decide : 0 < 7) (by decide : 6 ≤ 7) board sixCore (by omega) few actual
  obtain ⟨second, second_actual⟩ := PhysicalOnePointExtension.exists_extension
    (by decide : 0 < 7) (by decide : 7 ≤ 7) board
    (PhysicalOnePointExtension.joined (by decide : 0 < 7) (by decide : 6 ≤ 7) sixCore left)
    (by omega) few first_actual
  obtain ⟨p, x, distinct_sites, distinct_values, inside, measured⟩ := second_actual
  have pair_measured : ∀ i j, i < j →
      sqDist (p i) (p j) =
        x (joinedTwo left (fun k => second k.castSucc) (second 6) i j) := by
    intro i j ordered
    rw [← double_extension_agrees left second i j ordered]
    exact measured i j ordered
  have deletion_large (omitted : Fin 8) :
      7 ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card := by
    apply seven
    · intro point member
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
      exact inside i
    · rw [Finset.card_image_of_injective _ distinct_sites]
      simp
  exact excludes ambient covered left (fun k => second k.castSucc) (second 6)
    p distinct_sites (fun i => subset (inside i)) x distinct_values pair_measured deletion_large

end Erdos132.CoreFourCataloguePair

#print axioms Erdos132.CoreFourCataloguePair.excludes

#print axioms Erdos132.CoreFourCataloguePair.excludes_core
