import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Noncommutative expansion isolating the two rank-one corrections. -/
theorem two_square_ring_shift {R : Type*} [Ring R] (J Q S T : R) :
    (J-Q+S)*(J-Q+T) =
      Q*Q-Q*T-S*Q+S*T+J*(J-Q+T)+(S-Q)*J := by
  noncomm_ring

/-- Exact diagonal of the square of a symmetric binary matrix. -/
theorem two_square_binary_diagonal {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℤ) (hs : ∀ i j, Q i j = Q j i)
    (hb : ∀ i j, Q i j = 0 ∨ Q i j = 1) (i : ι) :
    (Q*Q) i i = ∑ j, Q i j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hs i j]
  rcases hb i j with h | h <;> rw [h] <;> norm_num

/-- Center the degree-class residual diagonal at the mean high-neighbor count. -/
theorem two_square_centered_diagonal (t d u h x c p : ℝ) :
    t+d-d*u-h+c*(1-u)+p =
      t+(1-x)*d+c+p-(d+x+c)*u-(h-x*(d+u)) := by
  ring

/-- At the center of a square gap, both square offsets are odd on the limiting scale. -/
theorem two_square_odd_product (a b : ℤ) :
    (1-2*a)*(1-2*b) ≤ -3 ∨ -1 ≤ (1-2*a)*(1-2*b) := by
  have h : (1-2*a)*(1-2*b) = 2*(2*a*b-a-b)+1 := by ring
  omega

/-- Exact minimum weighted diagonal cost for odd-product sectors. -/
theorem two_square_weighted_absolute (x p : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hp : p ≤ -3 ∨ -1 ≤ p) :
    2*x^2-x+1/2 ≤ (1-x)*|p+3/2-x|+x*|p+1/2-x| := by
  have h0 : 0 ≤ 1-x := by linarith
  have h1 : 0 ≤ 1-2*x := by linarith
  have h2 := mul_nonneg hx h1
  rcases hp with hp | hp
  · have ha := mul_le_mul_of_nonneg_left (neg_le_abs (p+3/2-x)) h0
    have hb := mul_le_mul_of_nonneg_left (neg_le_abs (p+1/2-x)) hx
    nlinarith only [ha,hb,hp,hx,h2]
  · have ha := mul_le_mul_of_nonneg_left (le_abs_self (p+3/2-x)) h0
    have hb := mul_le_mul_of_nonneg_left (neg_le_abs (p+1/2-x)) hx
    have hc := mul_nonneg h1 (show 0 ≤ p+1 by linarith)
    nlinarith only [ha,hb,hc]

/-- The optimized rational constant comes from a global nonnegative factorization. -/
theorem two_square_rank_margin (x : ℝ) :
    (14/243 : ℝ)*(9/4)*(3/2-2*x) ≤ (2*x^2-x+1/2)^2 := by
  have h : 0 ≤ 6*x^2-4*x+3 := by
    nlinarith [sq_nonneg (x-1/3)]
  have hm := mul_nonneg (sq_nonneg (6*x-1)) h
  nlinarith only [hm]

/-- Scalar trace-norm/Frobenius budget underlying the linear rank bound. -/
theorem two_square_rank_budget (x R E L : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hR : 0 ≤ R)
    (hL : 2*x^2-x+1/2 ≤ L)
    (hE : E ≤ (9/4)*(3/2-2*x)) (hLE : L^2 ≤ R*E) :
    (14/243 : ℝ) ≤ R := by
  have hB : 0 ≤ 2*x^2-x+1/2 := by
    nlinarith [sq_nonneg (x-1/4)]
  have hsq := mul_nonneg (sub_nonneg.mpr hL)
    (show 0 ≤ L+(2*x^2-x+1/2) by linarith)
  have hRE := mul_nonneg hR (sub_nonneg.mpr hE)
  have hm := two_square_rank_margin x
  by_contra! hlt
  have hs := mul_pos (sub_pos.mpr hlt)
    (show 0 < (9/4 : ℝ)*(3/2-2*x) by linarith)
  nlinarith only [hsq,hRE,hm,hLE,hs]

end Erdos552

#print axioms Erdos552.two_square_ring_shift
#print axioms Erdos552.two_square_binary_diagonal
#print axioms Erdos552.two_square_centered_diagonal
#print axioms Erdos552.two_square_odd_product
#print axioms Erdos552.two_square_weighted_absolute
#print axioms Erdos552.two_square_rank_margin
#print axioms Erdos552.two_square_rank_budget
