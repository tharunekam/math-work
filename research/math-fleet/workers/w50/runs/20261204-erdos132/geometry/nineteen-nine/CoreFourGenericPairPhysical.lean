import CoreFourGenericPairCover
import IndexedPalette

namespace Erdos132.CoreFourGenericPairPhysical

open Erdos132.PlanarGram Erdos132.CoreFourGenericPairCover
open scoped Classical

/-- The generic profile pair obstruction follows from ordinary-distance
lower bounds on the seven-site deletion sets. -/
theorem excludes (a b : Fin 6) (rank : Fin 7) (order : b ≤ a)
    (p : Fin 8 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) = x (joinedLabel a b rank i j))
    (large : ∀ omitted : Fin 8,
      7 ≤ (((Finset.univ.erase omitted).image p).offDiag.image
        (fun pair => dist pair.1 pair.2)).card) : False := by
  have edges : ∀ i j, i < j → sqDist (p i) (p j) =
      x (Erdos132.ReflectedPattern.colour (k := 7) (pairWord a b rank) i j) := by
    intro i j ordered
    simpa only [word_agrees a b rank i j ordered] using measured i j ordered
  have full : AllSevenColors (pairWord a b rank) :=
    Erdos132.IndexedPalette.after_deletion p x _ edges large
  exact excludes_measured_pair a b rank order full p hp x hx measured

end Erdos132.CoreFourGenericPairPhysical

#print axioms Erdos132.CoreFourGenericPairPhysical.excludes
