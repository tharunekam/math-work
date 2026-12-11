import Mathlib

namespace Erdos552

/-- Centered degrees obey an exact affine action if the leave is regular. -/
theorem regular_leave_centered_action {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (g : ι → ℝ) (mu s : ℝ)
    (hg : ∀ i, ∑ j, A i j = g i)
    (hAg : ∀ i, ∑ j, A i j * g j = g i+s) (i : ι) :
    (∑ j, A i j * (g j-mu)) =
      (1-mu)*(g i-mu)+(s+(1-mu)*mu) := by
  calc
    (∑ j, A i j * (g j-mu)) =
        (∑ j, A i j * g j) - (∑ j, A i j * mu) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = g i+s-g i*mu := by rw [← Finset.sum_mul, hg, hAg]
    _ = _ := by ring

/-- The centered affine action has a squared norm with no cross term. -/
theorem regular_leave_centered_square {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (a b : ℝ) (hs : ∑ i, u i = 0) :
    (∑ i, (a*u i+b)^2) =
      a^2*(∑ i, u i^2)+(Fintype.card ι : ℝ)*b^2 := by
  calc
    (∑ i, (a*u i+b)^2) =
        ∑ i, (a^2*u i^2+(2*a*b)*u i+b^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, nsmul_eq_mul]

/-- Positive centered variance allows the exact norm budget to be divided. -/
theorem regular_leave_norm_comparison (v a b n cap : ℝ)
    (hv : 0<v) (hn : 0≤n)
    (h : a^2*v+n*b^2≤cap*v) : a^2≤cap := by
  by_contra! hbad
  have hpos := mul_pos (sub_pos.mpr hbad) hv
  have hnon := mul_nonneg hn (sq_nonneg b)
  nlinarith

/-- The strict nonregular constant-leave order bound, after graph extraction.
Here t is minimum degree minus one, mu the mean, D the maximum, r the
leave degree and s the common two-step row budget. -/
theorem regular_leave_irregular_order (N t mu D r s : ℝ)
    (ht : 1≤t) (hm : t+1<mu)
    (hs : t*(t+1)≤s) (hD : t*D≤s)
    (hN : s+r=N-1) (hb : (mu-1)^2≤D-1+r) :
    2*t^2<N-1 := by
  have ht0 : 0<t := by linarith
  have hdiff : 0<mu-1-t := by linarith
  have hsum : 0<mu-1+t := by linarith
  have hsq : t^2<(mu-1)^2 := by nlinarith [mul_pos hdiff hsum]
  have hleft := mul_lt_mul_of_pos_left (hsq.trans_le hb) ht0
  have hprod := mul_le_mul_of_nonneg_left hs (show 0≤t-1 by linarith)
  have hbound : t*(D-1+r)≤t*(N-1)-t^3 := by
    nlinarith [congrArg (fun x : ℝ => t*x) hN]
  have hstrict : 0<t*(N-1-2*t^2) := by nlinarith
  by_contra! hh
  have hbad := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) (show N-1-2*t^2≤0 by linarith)
  linarith

theorem regular_leave_edge_norm_bound (x y : ℝ) :
    -(x^2+y^2)≤2*x*y := by
  nlinarith [sq_nonneg (x+y)]

end Erdos552

#print axioms Erdos552.regular_leave_centered_action
#print axioms Erdos552.regular_leave_centered_square
#print axioms Erdos552.regular_leave_norm_comparison
#print axioms Erdos552.regular_leave_irregular_order
#print axioms Erdos552.regular_leave_edge_norm_bound
