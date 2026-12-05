prelude
import Init.Data.Int.Pow
import Init.Omega
import Init.Grind

namespace DisjointTriplePlanes

/-- The exact external-plane incidence count for three-point lines implies
at least three planes through each outside point miss the specified plane. -/
theorem at_least_three (n t e : Int) (hn : 5 ≤ n)
    (hcount : 3*(n+1)*e =
      3*n*t^2 - 3*(2*n^2+5*n+2)*t + 2*(2*n+3)*(n+1)^2) : 3 ≤ e := by
  let u := n-5
  let z := 6*n*t-3*(2*n^2+5*n+2)
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hu2 : 0 ≤ u^2 := Int.pow_nonneg hu
  have hu3 : 0 ≤ u^3 := Int.pow_nonneg hu
  have hu4 : 0 ≤ u^4 := Int.pow_nonneg hu
  have hz : 0 ≤ z^2 := Int.sq_nonneg z
  have hidentity :
      36*n*(n+1)*(e-2) = z^2 + 12*u^4 + 228*u^3 + 1443*u^2 + 3150*u + 639 := by
    calc
      _ = 12*n*(3*(n+1)*e) - 72*n*(n+1) := by grind
      _ = _ := by rw [hcount]; dsimp [z,u]; grind
  have hp : 0 < 36*n*(n+1)*(e-2) := by rw [hidentity]; omega
  have hnn : 0 ≤ 36*n*(n+1) := Int.mul_nonneg (by omega) (by omega)
  by_cases he : 3 ≤ e
  · exact he
  · have hle : e-2 ≤ 0 := by omega
    have hnp := Int.mul_nonpos_of_nonneg_of_nonpos hnn hle
    omega

end DisjointTriplePlanes

#print axioms DisjointTriplePlanes.at_least_three
