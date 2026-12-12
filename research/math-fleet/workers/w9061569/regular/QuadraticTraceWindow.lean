import Mathlib

namespace Erdos552

theorem quadratic_trace_pair_identity (x y d : ℝ) :
    -2*(x*(x^2-d)+y*(y^2-d))-((x^2-d)^2+(y^2-d)^2) =
      -2*((x^2+y^2)/2-d)*((x^2+y^2)/2-d+(x+y)) -
      (x+y)*(x+y+2)*(x-y)^2/2 := by
  ring

theorem quadratic_trace_ordinary (a c z : ℝ)
    (hz : a^2 ≤ z)
    (ha : a ≤ -3 ∨ a = -2 ∨ a = 0 ∨ 1 ≤ a) :
    -2*c*(c+a)-a*(a+2)*z/2 ≤ 2 := by
  have hz0 : 0 ≤ z := le_trans (sq_nonneg a) hz
  rcases ha with h | h | h | h
  · have hp : 1 ≤ a*(a+2) := by
      nlinarith [mul_nonneg (show 0 ≤ -a-3 by linarith)
        (show 0 ≤ 1-a by linarith)]
    nlinarith [sq_nonneg (2*c+a), mul_nonneg (sub_nonneg.mpr hp) hz0]
  · subst a
    nlinarith [sq_nonneg (c-1)]
  · subst a
    nlinarith [sq_nonneg c]
  · have hp : 1 ≤ a*(a+2) := by
      nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith)
        (show 0 ≤ a+3 by linarith)]
    nlinarith [sq_nonneg (2*c+a), mul_nonneg (sub_nonneg.mpr hp) hz0]

theorem quadratic_trace_integer_pair (x y d : ℝ) (a : ℤ)
    (hxy : x*y ≤ 0) (ha : x+y = (a : ℝ)) (hne : a ≠ -1) :
    -2*(x*(x^2-d)+y*(y^2-d))-((x^2-d)^2+(y^2-d)^2) ≤ 2 := by
  have hz : (a : ℝ)^2 ≤ (x-y)^2 := by
    rw [← ha]
    nlinarith
  have hi : a ≤ -3 ∨ a = -2 ∨ a = 0 ∨ 1 ≤ a := by omega
  have hr : (a : ℝ) ≤ -3 ∨ (a : ℝ) = -2 ∨ (a : ℝ) = 0 ∨ 1 ≤ (a : ℝ) := by
    rcases hi with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  rw [quadratic_trace_pair_identity, ha]
  exact quadratic_trace_ordinary (a : ℝ) ((x^2+y^2)/2-d) ((x-y)^2) hz hr

theorem quadratic_trace_special (b d : ℝ) :
    -2*(b-d+1/2)*(b-d-1/2)+(4*b+1)/2 =
      2*d+1-2*(b-d)*(b-d-1) := by
  ring

theorem quadratic_trace_window (m k : ℤ) (hm : 1 ≤ m)
    (hk : k ≤ -m ∨ m+1 ≤ k) :
    2*m^2+1-2*k*(k-1) ≤ 0 := by
  rcases hk with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -k-m by omega)
      (show 0 ≤ m+1-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ k-m-1 by omega)
      (show 0 ≤ k+m by omega)]

theorem quadratic_trace_special_cap (d k : ℤ) :
    2*d+1-2*k*(k-1) ≤ 2*d+1 := by
  have h : k ≤ 0 ∨ 1 ≤ k := by omega
  rcases h with h | h
  · nlinarith [mul_nonneg (show 0 ≤ -k by omega)
      (show 0 ≤ 1-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ k by omega)
      (show 0 ≤ k-1 by omega)]

theorem quadratic_trace_shift_identity (x d : ℝ) :
    2*(x+1)*((x+1)^2-d)-((x+1)^2-d)^2 =
      -2*x*(x^2-d)-(x^2-d)^2+2*x+1 := by
  ring

theorem quadratic_trace_finite (D R n d B : ℝ)
    (hn : 0 ≤ n) (hd : 0 < d)
    (hD : (297/1000 : ℝ)*n*d ≤ D)
    (hR : R ≤ (69/5000 : ℝ)*n*d)
    (hN : n ≤ n*d/10000)
    (hB : D-7*R-n ≤ d*B) :
    n/5 ≤ B := by
  have hnd : 0 ≤ n*d := mul_nonneg hn hd.le
  have h : d*(n/5) ≤ d*B := by nlinarith
  by_contra hnot
  have hlt : B < n/5 := lt_of_not_ge hnot
  nlinarith [mul_pos hd (sub_pos.mpr hlt)]

end Erdos552

#print axioms Erdos552.quadratic_trace_pair_identity
#print axioms Erdos552.quadratic_trace_ordinary
#print axioms Erdos552.quadratic_trace_integer_pair
#print axioms Erdos552.quadratic_trace_special
#print axioms Erdos552.quadratic_trace_window
#print axioms Erdos552.quadratic_trace_special_cap
#print axioms Erdos552.quadratic_trace_shift_identity
#print axioms Erdos552.quadratic_trace_finite
