prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.ConvexPair

/-- A ternary template restricted to two varying integer masses, after collecting terms
with the other colours. The two cubic terms encode possible arcs between the marked pair. -/
def score (a b c u v w i j x y : Int) : Int :=
  a*x*x + (b+b)*x*y + c*y*y + u*x + v*y + w + i*x*x*y + j*x*y*y

theorem gap (a b c u v w i j x y : Int) :
    x*score a b c u v w i j (x+y) 0 + y*score a b c u v w i j 0 (x+y) =
      (x+y)*score a b c u v w i j x y + ((x+y)*x*y)*(a+c-b-b-i*x-j*y) := by
  unfold score
  simp only [Int.mul_zero,Int.add_zero,Int.zero_add,Int.sub_eq_add_neg,
    Int.mul_neg,Int.mul_add,Int.mul_left_comm,Int.mul_comm]
  omega

theorem boundary (a b c u v w i j x y bound : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < x+y)
    (curvature : 0 ≤ a+c-b-b-i*x-j*y)
    (left : score a b c u v w i j (x+y) 0 ≤ bound)
    (right : score a b c u v w i j 0 (x+y) ≤ bound) :
    score a b c u v w i j x y ≤ bound := by
  have g := gap a b c u v w i j x y
  have nn := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hm) hx) hy) curvature
  have l := Int.mul_le_mul_of_nonneg_left left hx
  have r := Int.mul_le_mul_of_nonneg_left right hy
  have total : (x+y)*score a b c u v w i j x y ≤ (x+y)*bound := by
    rw [Int.add_mul x y bound]
    omega
  apply Classical.byContradiction
  intro h
  have bad : bound < score a b c u v w i j x y := by omega
  have strict := Int.mul_lt_mul_of_pos_left bad hm
  omega

#print axioms gap
#print axioms boundary
end FleetHelpers.ConvexPair
