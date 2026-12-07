prelude
import Init.Data.Int.Lemmas
import Init.Omega

namespace FleetHelpers.PairInertiaEdge

theorem deleteVertex (edges smaller vertices degree slope charge bound : Int)
    (hEdges : smaller + degree ≤ edges) (hDegree : slope ≤ degree)
    (hOld : slope * vertices ≤ smaller + charge * bound) :
    slope * (vertices + 1) ≤ edges + charge * bound := by
  simp only [Int.mul_add, Int.mul_one]
  omega

theorem advanceSlope (edges vertices bound slope charge : Int)
    (hPrevious : slope * vertices ≤ edges + charge * bound)
    (hColor : vertices ≤ slope * bound) :
    (slope + 1) * vertices ≤ edges + (charge + slope) * bound := by
  simp only [Int.add_mul, Int.one_mul]
  omega

theorem combineComponents (e₁ e₂ n₁ n₂ m₁ m₂ slope charge : Int)
    (h₁ : slope * n₁ ≤ e₁ + charge * m₁)
    (h₂ : slope * n₂ ≤ e₂ + charge * m₂) :
    slope * (n₁ + n₂) ≤ (e₁ + e₂) + charge * (m₁ + m₂) := by
  simp only [Int.mul_add]
  omega

theorem pathBase (n m : Int) (hN : 2 ≤ n) (hNull : n ≤ 2 * m) :
    3 * n ≤ (n - 1) + 5 * m := by omega

theorem oddCycleBase (n m : Int) (hN : 5 ≤ n) (hNull : n - 1 ≤ 2 * m) :
    3 * n ≤ n + 5 * m := by omega

theorem combineTuran (e b n m : Int) (hSmall : b ≤ e)
    (hLarge : b + n - 2 * m ≤ e) :
    b + max 0 (n - 2 * m) ≤ e := by omega

end FleetHelpers.PairInertiaEdge
