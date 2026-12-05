import PhysicalChordSpectra
import RegularChordRealParts

namespace Erdos132.PhysicalChordSpectra

open Finset
open Erdos132.RingCrossCount (Pair direction)
open Erdos132.RegularRingCoordinates (rootValue)
open Erdos132.RegularChordOrder (angle phase)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

/-- A relative-direction coset enumeration gives all and only the real
parts needed by the physical cross-spectrum formula. -/
theorem cross_real_parts_of_cover (n m p : ℕ) [NeZero n] [NeZero m] (t : ℂ)
    (cover : Set.range (fun q : Pair n m => direction t q) =
      Set.range (fun j : Fin n => phase n p j.val)) :
    crossRealParts n m t = (range n).image (fun k => Real.cos (angle n p k)) :=
  Erdos132.RegularChordOrder.all_real_parts (fun q : Pair n m => direction t q) n p cover

/-- Enumeration of the unrotated root group also identifies its nonidentity
real parts. The identity is the unique index with real part one. -/
theorem internal_real_parts_of_cover (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (cover : Set.range (rootValue (n := n)) = Set.range (fun j : Fin n => phase n 0 j.val)) :
    internalRealParts n = ((range n).erase 0).image (fun k => Real.cos (angle n 0 k)) := by
  have faithful : Function.Injective (rootValue (n := n)) := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    exact h
  exact Erdos132.RegularChordOrder.nonidentity_real_parts (rootValue (n := n)) 1 faithful rfl hn cover

end Erdos132.PhysicalChordSpectra

#print axioms Erdos132.PhysicalChordSpectra.cross_real_parts_of_cover
#print axioms Erdos132.PhysicalChordSpectra.internal_real_parts_of_cover
