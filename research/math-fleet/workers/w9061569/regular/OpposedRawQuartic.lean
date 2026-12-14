import Mathlib

namespace Erdos552

theorem opposed_raw_center (d t v w : ℝ) :
    (t^2-d)^2+(6*t^2-2*d)*v+w =
      (t^2-d+3*v)^2+4*d*v+w-9*v^2 := by ring

theorem opposed_raw_small (k : ℕ) (d : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 7)
    (hd : 10 ≤ d) :
    d*(6*(k:ℝ)-10)-(9*(k:ℝ)-17) ≤
      d*(k:ℝ)*((k:ℝ)^2-1)/3 -
      (k:ℝ)*((k:ℝ)^2-1)*(3*(k:ℝ)^2-2)/60 := by
  interval_cases k <;> norm_num at * <;> linarith

theorem opposed_raw_long (k : ℝ) (hk : 8 ≤ k) :
    6*k-10 ≤ k*(k^2-1)/12 := by
  have h1 := mul_nonneg (show 0 ≤ k-8 by linarith)
      (show 0 ≤ k^2+8*k-9 by nlinarith [sq_nonneg k])
  nlinarith only [h1]

theorem opposed_raw_delete (d : ℝ) (hd : 23 ≤ d) :
    16*d-26 ≤ (d-4)^2 := by
  have h := mul_nonneg (show 0 ≤ d-23 by linarith)
      (show 0 ≤ d-1 by linarith)
  nlinarith only [h]

theorem opposed_raw_principal (d a : ℝ) (hd : 1 ≤ d) (ha : 0 ≤ a) :
    (d^2-d)^2+4*d^2*(d-1)*a ≤ ((d+a)^2-d)^2 := by
  have h := mul_nonneg (mul_nonneg (show 0 ≤ d by linarith)
      (show 0 ≤ d-1 by linarith)) (sq_nonneg a)
  nlinarith only [h,sq_nonneg (2*d*a+a^2)]

theorem opposed_raw_surplus (d N : ℝ) (hd : 23 ≤ d)
    (hN : N ≤ d^2+d/2+1) :
    0 ≤ 4*d^2*(d-1)-N*(2*d+1) := by
  have h1 := mul_nonneg (show 0 ≤ d^2+d/2+1-N by linarith)
      (show 0 ≤ 2*d+1 by linarith)
  have h2 := mul_nonneg (show 0 ≤ d-4 by linarith)
      (show 0 ≤ 2*d^2+2*d+11/2 by nlinarith [sq_nonneg d])
  nlinarith only [h1,h2]

theorem opposed_raw_graph (d N k q E H a : ℝ)
    (hN : N = d^2+d/2+k)
    (hE : d*E ≤ d*(d-1)*(N-d*(d-1))-H*a)
    (h : (6*d-9)*(N-1)-(10*d-17)*q*N ≤ d*E) :
    (9/10-k)*d^2+(5*k/2-267/40)*d+9-27*k/20+H*a
      ≤ (10*d-17)*N*(q-9/20) := by
  rw [hN] at hE h ⊢
  nlinarith only [hE,h]

theorem opposed_raw_positive (d k : ℝ) (hd : 23 ≤ d) (hk : k ≤ 1/2) :
    0 < (9/10-k)*d^2+(5*k/2-267/40)*d+9-27*k/20 := by
  have h1 := mul_nonneg (show 0 ≤ 1/2-k by linarith)
      (show 0 ≤ d^2-5*d/2+27/20 by nlinarith [sq_nonneg (d-2)])
  have h2 := mul_nonneg (show 0 ≤ d by linarith)
      (show 0 ≤ 2*d/5-217/40 by linarith)
  nlinarith only [h1,h2]

end Erdos552

#print axioms Erdos552.opposed_raw_center
#print axioms Erdos552.opposed_raw_small
#print axioms Erdos552.opposed_raw_long
#print axioms Erdos552.opposed_raw_delete
#print axioms Erdos552.opposed_raw_principal
#print axioms Erdos552.opposed_raw_surplus
#print axioms Erdos552.opposed_raw_graph
#print axioms Erdos552.opposed_raw_positive
