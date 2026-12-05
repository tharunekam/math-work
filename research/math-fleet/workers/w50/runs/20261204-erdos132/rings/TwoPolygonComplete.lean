import TwoPolygonRare
import SmallRingAllCases

namespace Erdos132.TwoPolygonComplete

open Erdos132.RegularRingCoordinates (polygon)
open OMA.S_erdos_132 (rareDistances)

/-- Every union of two full concentric regular polygons of unequal positive radii
with at least five vertices realizes two rare distances, for all angles and orders. -/
theorem two_rare {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) (sites : 5 ≤ n+m) :
    2 ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card :=
  TwoPolygonRare.all_orders SmallRingCases.all_checked c a b ha hb radii sites

/-- Both assertions for this family, with the explicit threshold uniform in
orders, phase, scale and center. -/
theorem two_and_divergence {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) (sites : 5 ≤ n+m) :
    let R := (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card
    2 ≤ R ∧ ∀ k : ℕ, 20*k+30 ≤ n+m → k ≤ R :=
  ⟨two_rare c a b ha hb radii sites, fun k h => TwoRegularPolygons.divergence k c a b ha hb radii h⟩

end Erdos132.TwoPolygonComplete
#print axioms Erdos132.TwoPolygonComplete.two_rare
#print axioms Erdos132.TwoPolygonComplete.two_and_divergence
