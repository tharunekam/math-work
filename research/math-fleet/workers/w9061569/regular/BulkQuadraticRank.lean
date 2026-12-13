import Mathlib

namespace Erdos552

theorem bulk_quad_polynomial (d b c w x : ℝ)
    (hs : b + c = 2*d-3) (hw : w = c-b) :
    4*((x^2-x-b)*(x^2+x-c)-((x^2-d)^2+2*(x^2-d)+w*x)) =
      -4*d+9-w^2 := by
  have hc : c = 2*d-3-b := by linarith
  subst w
  rw [hc]
  ring

theorem bulk_quad_trace (d N h S m n T b c w : ℝ)
    (hsum : m+n = (N-2)/2) (hdiff : m-n = -T)
    (hs : b+c = 2*d-3) (hw : w = c-b)
    (htrace : d*N+h = S+m*(1+2*b)+n*(1+2*c)) :
    h = S-N-2*d+2+T*w := by
  have hp : m*(1+2*b)+n*(1+2*c) =
      (m+n)*(1+(b+c))+(m-n)*(b-c) := by ring
  have hw' : b-c = -w := by linarith
  have hp' : m*(1+2*b)+n*(1+2*c) = (N-2)/2*(2*d-2)+T*w := by
    rw [hp, hsum, hdiff, hs, hw']
    ring
  have he : d*N+h = S+(m*(1+2*b)+n*(1+2*c)) := by linarith
  rw [hp'] at he
  linarith [show (N-2)/2*(2*d-2) = N*d-N-2*d+2 by ring]

theorem bulk_quad_pin (B : ℤ) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 27/100)
    (hl : -(1/20 : ℝ) ≤ a-(B:ℝ)/2)
    (hu : a-(B:ℝ)/2 ≤ 1/20) : B=0 := by
  by_contra hn
  have hd : B ≤ -1 ∨ 1 ≤ B := by omega
  rcases hd with hd | hd
  · have h : (B:ℝ) ≤ -1 := by exact_mod_cast hd
    linarith
  · have h : 1 ≤ (B:ℝ) := by exact_mod_cast hd
    linarith

theorem bulk_quad_binary_row {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, q i = 0 ∨ q i = 1) :
    (∑ i, q i*q i) = ∑ i, q i := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  rcases hq i with h | h <;> rw [h] <;> norm_num

theorem bulk_quad_high_diagonal (d s w q : ℝ)
    (hd : 16 ≤ d) (hs : s ≤ d/2+1) (hq : q ≤ s) :
    q-d+(9-w^2)/4 ≤ -d/4 := by
  nlinarith [sq_nonneg w]

theorem bulk_quad_w_bound (d T w h E : ℝ)
    (hd : 0 < d) (hT : d/2 ≤ T)
    (hh : 0 ≤ h) (hh' : h ≤ 144*d)
    (hE : -4*d ≤ E) (hE' : E ≤ 4*d)
    (he : h = E+T*w) : -296 ≤ w ∧ w ≤ 296 := by
  constructor
  · by_contra! hn
    have hp := mul_pos (show 0 < T by linarith) (show 0 < -296-w by linarith)
    linarith
  · by_contra! hn
    have hp := mul_pos (show 0 < T by linarith) (show 0 < w-296 by linarith)
    linarith

theorem bulk_quad_rank_contradiction (d N s h w tr : ℝ)
    (hd : 100000 ≤ d) (hN : d^2 ≤ N)
    (hh : 0 ≤ h) (hh' : h ≤ 144*d)
    (hw : -296 ≤ w) (hw' : w ≤ 296)
    (hs : d/2-1 ≤ s)
    (htr : tr = N*(s+(1-w^2)/4)-(2*d-1)*h)
    (hcap : tr ≤ 36*d^2) : False := by
  have hwSq : w^2 ≤ (296:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ w+296 by linarith) (show 0 ≤ 296-w by linarith)]
  have hinner : d/4 ≤ s+(1-w^2)/4 := by nlinarith
  have hN0 : 0 ≤ N := by nlinarith [sq_nonneg d]
  have hlow := mul_le_mul_of_nonneg_left hinner hN0
  have hhigh : (2*d-1)*h ≤ 288*d^2 := by
    calc
      (2*d-1)*h ≤ (2*d)*h := mul_le_mul_of_nonneg_right (by linarith) hh
      _ ≤ (2*d)*(144*d) := mul_le_mul_of_nonneg_left hh' (by linarith)
      _ = 288*d^2 := by ring
  have hprod := mul_le_mul_of_nonneg_right hN (show 0 ≤ d/4 by linarith)
  have hstrict : 36*d^2 < d^2*d/4-288*d^2 := by
    nlinarith [mul_pos (show 0 < d^2 by positivity) (show 0 < d/4-324 by linarith)]
  linarith

end Erdos552

#print axioms Erdos552.bulk_quad_polynomial
#print axioms Erdos552.bulk_quad_trace
#print axioms Erdos552.bulk_quad_pin
#print axioms Erdos552.bulk_quad_binary_row
#print axioms Erdos552.bulk_quad_high_diagonal
#print axioms Erdos552.bulk_quad_w_bound
#print axioms Erdos552.bulk_quad_rank_contradiction
