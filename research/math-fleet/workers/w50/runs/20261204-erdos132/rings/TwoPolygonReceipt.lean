import TwoPolygonComplete
namespace Erdos132.TwoPolygonReceipt
open Erdos132.RegularRingCoordinates (polygon)
open OMA.S_erdos_132 (rareDistances)
theorem two_rare {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) (sites : 5 ≤ n+m) :
    2 ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card :=
  TwoPolygonComplete.two_rare c a b ha hb radii sites
theorem many (k : ℕ) {n m : ℕ} [NeZero n] [NeZero m] (c a b : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖) (sites : 20*k+30 ≤ n+m) :
    k ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card :=
  TwoRegularPolygons.divergence k c a b ha hb radii sites
end Erdos132.TwoPolygonReceipt
#print axioms Erdos132.TwoPolygonReceipt.two_rare
#print axioms Erdos132.TwoPolygonReceipt.many
