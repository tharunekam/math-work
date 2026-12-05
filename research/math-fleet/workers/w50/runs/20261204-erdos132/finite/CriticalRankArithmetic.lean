import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

namespace Erdos132.CriticalRankArithmetic

private theorem pairs (n : ℕ) : 2*n.choose 2+n=n^2 := by
  have h := Nat.cast_choose_two ℚ n
  have q : 2*(n.choose 2 : ℚ)+(n : ℚ)=(n : ℚ)^2 := by nlinarith only [h]
  exact_mod_cast q

/-- The excess over the tripartite edge count is at least n(n−3)/6. -/
theorem excess (n : ℕ) (three : 3 ≤ n) :
    n*(n-3) ≤ 6*(n.choose 2 - n^2/3) := by
  have p := pairs n
  have prod : n*((n-3)+3) = n*n := congrArg (fun z : ℕ => n*z) (Nat.sub_add_cancel three)
  have expanded : n*(n-3)+3*n=n^2 := by nlinarith only [prod]
  have floor : 3*(n^2/3) ≤ n^2 := by omega
  have cover : n.choose 2 ≤ (n.choose 2-n^2/3)+n^2/3 := by omega
  omega

/-- If the omitted lengths have total capacity M(R+2), with M²≤n³,
then n is bounded quadratically in the number of rare lengths. -/
theorem order_bound (n M R : ℕ) (cap : M^2 ≤ n^3)
    (budget : n.choose 2-n^2/3 ≤ M*(R+2)) : n ≤ 36*(R+2)^2+5 := by
  by_cases small : n ≤ 3
  · omega
  let u := n-3
  have u3 : u+3=n := Nat.sub_add_cancel (by omega)
  have linear : n*u ≤ 6*(M*(R+2)) := (excess n (by omega)).trans (Nat.mul_le_mul_left 6 budget)
  have sq : n^2*u^2 ≤ n^2*(36*n*(R+2)^2) := calc
    _ = (n*u)^2 := by ring
    _ ≤ (6*(M*(R+2)))^2 := Nat.pow_le_pow_left linear 2
    _ = M^2*(36*(R+2)^2) := by ring
    _ ≤ n^3*(36*(R+2)^2) := Nat.mul_le_mul_right _ cap
    _ = _ := by ring
  have reduced : u^2 ≤ 36*n*(R+2)^2 := by
    by_contra! high
    have pos : 0<n^2 := pow_pos (by omega : 0<n) _
    exact (not_lt_of_ge sq) (Nat.mul_lt_mul_of_pos_left high pos)
  have eq : u^2+6*n=n^2+9 := by
    have h : (u+3)^2=n^2 := congrArg (fun z : ℕ => z^2) u3
    nlinarith only [h,u3]
  by_contra! large
  have bound := Nat.mul_le_mul_left n (show 36*(R+2)^2+6 ≤ n by omega)
  nlinarith only [eq,bound,reduced]

end Erdos132.CriticalRankArithmetic
#print axioms Erdos132.CriticalRankArithmetic.excess
#print axioms Erdos132.CriticalRankArithmetic.order_bound
