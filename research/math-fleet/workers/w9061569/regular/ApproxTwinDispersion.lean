import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Ordered-pair cost is monotone for nonnegative integral counts. -/
theorem approx_twin_pair_cost (a b k : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (h : k ≤ a+b) :
    k*(k-1) ≤ a*(a-1)+2*a*b+b*(b-1) := by
  by_cases hz : a+b=0
  · have ha0 : a=0 := by omega
    have hb0 : b=0 := by omega
    have hk0 : k=0 := by omega
    simp [ha0, hb0, hk0]
  · have hp : 0 ≤ (a+b-k)*(a+b+k-1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hp]

/-- The smaller-clique shift costs extra exterior pairs. -/
theorem approx_twin_submax_cost (c b k : ℤ) (hc : 0 ≤ c)
    (hk : 1 ≤ k) (h : k+c ≤ b) :
    k*(k-1)+2*c*k+c*(c-1) ≤ b*(b-1) := by
  have hp : 0 ≤ (b-k-c)*(b+k+c-1) :=
    mul_nonneg (by omega) (by omega)
  nlinarith only [hp]

/-- Sum the pointwise ordered-pair bound. -/
theorem approx_twin_finite_cost {ι : Type*} (s : Finset ι)
    (a : ℤ) (b k : ι → ℤ) (ha : 0 ≤ a)
    (hb : ∀ x ∈ s, 0 ≤ b x) (hk : ∀ x ∈ s, 0 ≤ k x)
    (h : ∀ x ∈ s, k x ≤ a+b x) :
    (∑ x ∈ s, k x*(k x-1)) ≤
      ∑ x ∈ s, (a*(a-1)+2*a*b x+b x*(b x-1)) := by
  exact Finset.sum_le_sum fun x hx =>
    approx_twin_pair_cost a (b x) (k x) ha (hb x hx) (hk x hx) (h x hx)

/-- The common outside-neighborhood count controls Hamming distance. -/
theorem approx_twin_diameter_capacity (t ell S q cap K dist : ℤ)
    (hdist : dist = (t-1)*(t*ell-S)-q) (hcap : q ≤ cap)
    (hdiam : 2*dist ≤ K*t*(t-1)) :
    t*(t-1)*(2*ell-K)-2*(t-1)*S ≤ 2*cap := by
  nlinarith only [hdist,hcap,hdiam]

/-- For a size-d leave clique, small diameter forces large surplus. -/
theorem approx_twin_square_surplus (d h S K q dist : ℤ)
    (hdist : dist = (d-1)*(d*h-S)-q) (hcap : q ≤ h*(h-1))
    (hdiam : 2*dist ≤ K*d*(d-1)) :
    (d-1)*(2*d*h-2*S-K*d) ≤ 2*h*(h-1) := by
  nlinarith only [hdist,hcap,hdiam]

/-- The exterior ordered-pair budget is strictly smaller than that of the clique. -/
theorem approx_twin_regular_disjoint (d h q : ℤ)
    (hd : 2 ≤ d) (hh : 0 ≤ h) (hhd : h < d)
    (hcap : q ≤ h*(h-1)) : q < d*(d-1) := by
  have hp : 0 < (d-h)*(d+h-1) :=
    mul_pos (by omega) (by omega)
  nlinarith only [hp,hcap]

/-- Matched cells in even degree require distinct nonconstant rows. -/
theorem approx_twin_even_parity_budget (N t d h m z : ℤ)
    (hN : N=t*d+h) (hH : t-m ≤ h) (hZ : m ≤ z) :
    t*(d+1)-z ≤ N := by
  nlinarith only [hN,hH,hZ]

end Erdos552

#print axioms Erdos552.approx_twin_pair_cost
#print axioms Erdos552.approx_twin_submax_cost
#print axioms Erdos552.approx_twin_finite_cost
#print axioms Erdos552.approx_twin_diameter_capacity
#print axioms Erdos552.approx_twin_square_surplus
#print axioms Erdos552.approx_twin_regular_disjoint
#print axioms Erdos552.approx_twin_even_parity_budget
