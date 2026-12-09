import CoreFourCataloguePhysical
import CoreFourSupportedPair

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

end Erdos132.CoreFourCataloguePair

#print axioms Erdos132.CoreFourCataloguePair.excludes
