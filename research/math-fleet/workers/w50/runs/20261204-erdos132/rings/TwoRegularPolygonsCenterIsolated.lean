import TwoRegularPolygonsCenter

namespace Erdos132.CenterIsolated

open Erdos132.RegularRingCoordinates (polygon chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem exact_bound {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) :
    n+m+1 ≤ 20*(rareDistances ((polygon n c a ha ∪ polygon m c b hb) ∪ {chart c})).card+71 :=
  Erdos132.TwoRegularPolygonsCenter.all_orders_center c a b ha hb radii

end Erdos132.CenterIsolated

#print axioms Erdos132.CenterIsolated.exact_bound
