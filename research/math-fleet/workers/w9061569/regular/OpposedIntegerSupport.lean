import Mathlib

namespace Erdos552

theorem opposed_integer_first_long (k r : ℝ) (hk : 3 ≤ k)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    4*(1-r)^2*k-(4-8*r) ≤ k*(k^2-1)/3 := by
  have h1 := mul_nonneg hr (show 0 ≤ 2*k-2-k*r by
    have h := mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ 1/2-r by linarith)
    nlinarith)
  have h2 := mul_nonneg (show 0 ≤ k-3 by linarith)
      (mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ k+4 by linarith))
  nlinarith only [h1,h2]

theorem opposed_integer_second_long (k r : ℝ) (hk : 4 ≤ k)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    4*(1+r)^2*k-(4+24*r) ≤ k*(k^2-1)/3 := by
  have h1 := mul_nonneg (show 0 ≤ 1/2-r by linarith)
      (show 0 ≤ 10*k+4*k*r-24 by
        have h := mul_nonneg (show 0 ≤ k by linarith) hr
        nlinarith)
  have hp : 0 ≤ k^2+4*k-12 := by
    nlinarith [mul_nonneg (show 0 ≤ k-4 by linarith) (show 0 ≤ k+4 by linarith)]
  have h2 := mul_nonneg (show 0 ≤ k-4 by linarith) hp
  nlinarith only [h1,h2]

theorem opposed_integer_first_short (r : ℝ) :
    4*(1-r)^2-(4-8*r) = 4*r^2 ∧
    4*(1-r)^2*2-(4-8*r) = 2+8*(1/2-r)^2 := by
  constructor <;> ring

theorem opposed_integer_second_short (r : ℝ) (hr : 0 ≤ r) :
    4*(1+r)^2-(4+24*r) ≤ 4*r^2 ∧
    4*(1+r)^2*2-(4+24*r) = 2+8*(1/2-r)^2 ∧
    4*(1+r)^2*3-(4+24*r) = 8+12*r^2 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hr]
  · ring
  · ring

theorem opposed_integer_support_sum {ι : Type*} (S : Finset ι)
    (k E : ι → ℝ) (a b : ℝ)
    (h : ∀ i ∈ S, a*k i-b ≤ E i) :
    a*(∑ i ∈ S, k i)-b*(S.card : ℝ) ≤ ∑ i ∈ S, E i := by
  classical
  have h' := Finset.sum_le_sum h
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h'
  rw [mul_comm (S.card : ℝ) b] at h'
  exact h'

theorem opposed_integer_graph_plane (a b i q E p sigma alpha : ℝ)
    (hb : 0 ≤ b) (hp : p ≤ q)
    (h : a*i-b*p ≤ E) (hE : E ≤ sigma-2*alpha) :
    a*i-sigma+2*alpha ≤ b*q := by
  have hh := mul_le_mul_of_nonneg_left hp hb
  linarith

theorem opposed_integer_uniform (r q : ℝ) (hr : 0 ≤ r)
    (h : 4*(1+r)^2-3/2 ≤ (4+24*r)*q) :
    (10+Real.sqrt 46)/36 ≤ q := by
  let x := Real.sqrt (46:ℝ)
  have hx : x^2 = 46 := Real.sq_sqrt (by norm_num)
  have hiden : 4*(1+r)^2-3/2-(4+24*r)*((10+x)/36) =
      4*(r-(x-2)/12)^2 := by
    nlinarith only [hx]
  have hp : 0 < 4+24*r := by linarith
  apply le_of_mul_le_mul_left _ hp
  change (4+24*r)*((10+x)/36) ≤ (4+24*r)*q
  nlinarith only [h,hiden,sq_nonneg (r-(x-2)/12)]

end Erdos552

#print axioms Erdos552.opposed_integer_first_long
#print axioms Erdos552.opposed_integer_second_long
#print axioms Erdos552.opposed_integer_first_short
#print axioms Erdos552.opposed_integer_second_short
#print axioms Erdos552.opposed_integer_support_sum
#print axioms Erdos552.opposed_integer_graph_plane
#print axioms Erdos552.opposed_integer_uniform
