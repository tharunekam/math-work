import PhysicalChordLists
import ChordPhaseCoverage

namespace Erdos132.PhysicalChordSpectra

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (rootValue polygon)
open Erdos132.RingCrossCount (Pair direction)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.RingSquaredSpectra (squares)
open Erdos132.RegularChordOrder (phase)
open scoped Classical

theorem covered_cross_list (P : Model) (n m p : ℕ) [NeZero n] [NeZero m] (hn : 2 ≤ n) (hp : p ≤ 1)
    (cover : Set.range (fun q : Pair n m => direction P.phase q) =
      Set.range (fun j : Fin n => phase n p j.val)) :
    (Erdos132.RegularChordOrder.crossList n p ‖P.outerScale‖ ‖P.base‖).toFinset =
      squares (Erdos132.TwoRingGeometry.crossSpectrum (P.outer n) (P.inner m)) :=
  cross_list_physical P n m p hn hp (cross_real_parts_of_cover n m p P.phase cover)

theorem covered_internal_list (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c a : ℂ) (ha : a ≠ 0)
    (cover : Set.range (rootValue (n := n)) = Set.range (fun j : Fin n => phase n 0 j.val)) :
    (Erdos132.RegularChordOrder.internalList n ‖a‖).toFinset = squares (spectrum (polygon n c a ha)) :=
  internal_list_physical n hn c a ha (internal_real_parts_of_cover n hn cover)

end Erdos132.PhysicalChordSpectra
#print axioms Erdos132.PhysicalChordSpectra.covered_cross_list
#print axioms Erdos132.PhysicalChordSpectra.covered_internal_list
