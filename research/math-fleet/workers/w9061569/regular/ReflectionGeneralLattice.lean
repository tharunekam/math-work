import Mathlib

namespace Erdos552

theorem reflection_general_odd_quarter (n z : ℤ) (hn : n % 2 = 1) :
    1 ≤ |4*z-n| := by
  by_cases hz : 0 ≤ 4*z-n
  · rw [abs_of_nonneg hz]
    omega
  · rw [abs_of_neg (lt_of_not_ge hz)]
    omega

theorem reflection_general_odd_debit (n x y : ℝ) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hx' : 4*x ≤ n) (hy : 0 ≤ y)
    (hxy : 1/4 ≤ x+y) :
    (n-4*x)^2 ≤ n^2-1+16*y^2 := by
  by_cases h : x ≤ 1/4
  · have h1 := mul_nonneg (show 0 ≤ y-(1/4-x) by linarith)
        (show 0 ≤ y+(1/4-x) by linarith)
    have h2 := mul_nonneg hx (show 0 ≤ n-1 by linarith)
    nlinarith only [h1,h2]
  · have h1 := mul_nonneg (show 0 ≤ 4*x-1 by linarith)
        (show 0 ≤ (n-1)+(n-4*x) by linarith)
    nlinarith only [h1,hn,sq_nonneg y]

theorem reflection_general_odd_support (l m f g E delta k : ℝ)
    (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h0 : 2*l*m^2-(4*m^3+2*m)/3+2*m*|l-m| ≤ f)
    (h1 : 2*(l+1)*m^2-(4*m^3+2*m)/3+2*m*|l+1-m| ≤ g)
    (hD : k*(2*l+1) ≤ delta)
    (hE : (f+g)/2+delta ≤ E) :
    (2*l+1)*m^2-(4*m^3+2*m)/3+m+k*(2*l+1) ≤ E := by
  have hab : 1 ≤ |l-m|+|l+1-m| := by
    linarith only [neg_le_abs (l-m), le_abs_self (l+1-m)]
  have hp := mul_le_mul_of_nonneg_left hab hm
  nlinarith only [h0,h1,hE,hp,hD]

theorem reflection_general_budget {ι : Type*} (S : Finset ι)
    (n s t e b : ι → ℝ) (m k : ℝ)
    (h : ∀ i ∈ S, m^2*n i-((4*m^3+2*m)/6-m)*s i-((4*m^3+2*m)/6)*t i+k*b i ≤ e i) :
    m^2*(∑ i ∈ S, n i)-((4*m^3+2*m)/6-m)*(∑ i ∈ S, s i)
       -((4*m^3+2*m)/6)*(∑ i ∈ S, t i)+k*(∑ i ∈ S, b i) ≤ ∑ i ∈ S, e i := by
  classical
  have h' := Finset.sum_le_sum (fun i hi => h i hi)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  exact h'

theorem reflection_general_graph (m s t b i k a sigma E : ℝ)
    (hE : E ≤ sigma-2*a)
    (h : m^2*b-((4*m^3+2*m)/6-m)*s-((4*m^3+2*m)/6)*t+k*i ≤ E) :
    m^2*b+k*i-sigma+2*a ≤ ((4*m^3+2*m)/6-m)*s+((4*m^3+2*m)/6)*t := by
  linarith only [hE,h]

end Erdos552

#print axioms Erdos552.reflection_general_odd_quarter
#print axioms Erdos552.reflection_general_odd_debit
#print axioms Erdos552.reflection_general_odd_support
#print axioms Erdos552.reflection_general_budget
#print axioms Erdos552.reflection_general_graph
