import PhysicalChordSpectra
import RegularChordOrder

namespace Erdos132.PhysicalChordSpectra

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.RegularRingCoordinates (polygon)
open Erdos132.RingSquaredSpectra (squares)
open Erdos132.RegularChordOrder (angle)
open scoped Classical

/-- Real-part enumeration of the root phases identifies the exact finite set
of squared lengths with the numerical cosine progression. -/
theorem cross_to_order (P : Model) (n m p : ℕ) [NeZero n] [NeZero m]
    (phases : crossRealParts n m P.phase = (range n).image (fun k => Real.cos (angle n p k))) :
    squares (Erdos132.TwoRingGeometry.crossSpectrum (P.outer n) (P.inner m)) =
      Erdos132.RegularChordOrder.crossSpectrum n p ‖P.outerScale‖ ‖P.base‖ := by
  simp only [physical_cross,phases,Finset.image_image,Function.comp_def,
    Erdos132.RegularChordOrder.crossSpectrum,Erdos132.RegularChordOrder.sqChord,cosineLaw]

theorem internal_to_order (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0)
    (phases : internalRealParts n = ((range n).erase 0).image (fun k => Real.cos (angle n 0 k))) :
    squares (spectrum (polygon n c a ha)) = Erdos132.RegularChordOrder.internalSpectrum n ‖a‖ := by
  simp only [physical_internal,phases,Finset.image_image,Function.comp_def,
    Erdos132.RegularChordOrder.internalSpectrum,Erdos132.RegularChordOrder.sqChord,cosineLaw]

theorem cross_list_physical (P : Model) (n m p : ℕ) [NeZero n] [NeZero m] (hn : 2 ≤ n) (hp : p ≤ 1)
    (phases : crossRealParts n m P.phase = (range n).image (fun k => Real.cos (angle n p k))) :
    (Erdos132.RegularChordOrder.crossList n p ‖P.outerScale‖ ‖P.base‖).toFinset =
      squares (Erdos132.TwoRingGeometry.crossSpectrum (P.outer n) (P.inner m)) :=
  (Erdos132.RegularChordOrder.cross_list_spectrum hn hp _ _).trans (cross_to_order P n m p phases).symm

theorem internal_list_physical (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c a : ℂ) (ha : a ≠ 0)
    (phases : internalRealParts n = ((range n).erase 0).image (fun k => Real.cos (angle n 0 k))) :
    (Erdos132.RegularChordOrder.internalList n ‖a‖).toFinset = squares (spectrum (polygon n c a ha)) :=
  (Erdos132.RegularChordOrder.internal_list_spectrum hn _).trans (internal_to_order n c a ha phases).symm

end Erdos132.PhysicalChordSpectra

#print axioms Erdos132.PhysicalChordSpectra.cross_to_order
#print axioms Erdos132.PhysicalChordSpectra.internal_to_order
#print axioms Erdos132.PhysicalChordSpectra.cross_list_physical
#print axioms Erdos132.PhysicalChordSpectra.internal_list_physical
