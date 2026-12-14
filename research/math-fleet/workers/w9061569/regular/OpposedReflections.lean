import Mathlib

namespace Erdos552

theorem opposed_reflection_support (n m : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : 0 ≤ (n-m)*(n-m-1)) :
    m*(m+1)*n-m*(m+1)*(2*m+1)/3 ≤ n*(n^2-1)/3 := by
  have hp := mul_nonneg h (show 0 ≤ n+2*m+1 by linarith)
  nlinarith only [hp]

theorem opposed_reflection_even (n t z : ℝ) (hn : 4 ≤ n)
    (ht : 0 ≤ t) (ht' : t ≤ 6) (hz : z ≤ n/2-1) :
    t*z ≤ n*(n^2-1)/3-6*n+10 := by
  have h1 := mul_nonneg (show 0 ≤ n-2 by linarith)
      (show 0 ≤ n-4 by linarith)
  have h2 := mul_nonneg h1 (show 0 ≤ n+6 by linarith)
  have h3 := mul_le_mul_of_nonneg_left hz ht
  have h4 := mul_nonneg (show 0 ≤ 6-t by linarith)
      (show 0 ≤ n/2-1 by linarith)
  nlinarith only [h2,h3,h4]

theorem opposed_reflection_odd (n t z : ℝ) (hn : 3 ≤ n) :
    t*z ≤ 4*n*z^2+t^2*n/144 := by
  have h1 := mul_nonneg (show 0 ≤ n-3 by linarith)
      (show 0 ≤ 4*z^2+t^2/144 by positivity)
  nlinarith only [h1,sq_nonneg (24*z-t)]

theorem opposed_reflection_singleton (t z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 6) :
    t*z ≤ 4+4*z^2+t^2/144 := by
  have h1 := mul_nonneg (show 0 ≤ 6-t by linarith)
      (show 0 ≤ 6+t by linarith)
  nlinarith only [h1,sq_nonneg (8*z-t)]

theorem opposed_reflection_sum {ι : Type*} (S : Finset ι)
    (n e z s u : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ S, 6*n i-5*(s i+u i)+t*z i-t^2*n i/144 ≤ e i) :
    6*(∑ i ∈ S, n i)-5*((∑ i ∈ S, s i)+(∑ i ∈ S, u i))+
      t*(∑ i ∈ S, z i)-(t^2/144)*(∑ i ∈ S, n i) ≤ ∑ i ∈ S, e i := by
  classical
  have hp : ∀ i ∈ S, 6*n i-5*(s i+u i)+t*z i-(t^2/144)*n i ≤ e i := by
    intro i hi
    have hh := h i hi
    have heq : t^2*n i/144 = (t^2/144)*n i := by ring
    rw [heq] at hh
    exact hh
  have h' := Finset.sum_le_sum (fun i hi => hp i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  exact h'

theorem opposed_reflection_graph (q s u a rho t E : ℝ)
    (hs : s ≤ q) (hu : u ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 6)
    (hE : E ≤ 3/2-2*a)
    (h : 6-5*(s+u)+t*(1-rho+s-u)/2-t^2/144 ≤ E) :
    9/20+a/5+t*(1-rho)/20-t^2/1440 ≤ q := by
  have h1 := mul_nonneg (show 0 ≤ 5-t/2 by linarith) (show 0 ≤ q-s by linarith)
  have h2 := mul_nonneg (show 0 ≤ 5+t/2 by linarith) (show 0 ≤ q-u by linarith)
  nlinarith only [hE,h,h1,h2]

theorem opposed_reflection_optimize (q a rho : ℝ)
    (hr : 0 ≤ rho) (hr' : rho ≤ 1)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 6 →
        9/20+a/5+t*(1-rho)/20-t^2/1440 ≤ q) :
    9/20+a/5 ≤ q ∧
    (5/6 ≤ rho → 9/20+a/5+9/10*(1-rho)^2 ≤ q) ∧
    (rho ≤ 5/6 → 17/40+a/5+3/10*(1-rho) ≤ q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h 0 (by norm_num) (by norm_num)
    linarith
  · intro hrho
    have h0 := h (36*(1-rho)) (by linarith) (by linarith)
    nlinarith only [h0]
  · intro hrho
    have h0 := h 6 (by norm_num) (by norm_num)
    linarith only [h0]

end Erdos552

#print axioms Erdos552.opposed_reflection_support
#print axioms Erdos552.opposed_reflection_even
#print axioms Erdos552.opposed_reflection_odd
#print axioms Erdos552.opposed_reflection_singleton
#print axioms Erdos552.opposed_reflection_sum
#print axioms Erdos552.opposed_reflection_graph
#print axioms Erdos552.opposed_reflection_optimize
