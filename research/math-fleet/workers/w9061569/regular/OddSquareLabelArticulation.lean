import Mathlib

namespace Erdos552

open scoped BigOperators

/-- A matching omitting a separator label and at most one outside label
has this exact odd-component capacity. -/
theorem odd_separator_barrier (k o matched omitted : ℤ)
    (hm : matched ≤ k-1) (he : 0 ≤ omitted ∧ omitted ≤ 1)
    (hc : o ≤ matched+omitted) :
    o ≤ k ∧ (o=k → matched=k-1 ∧ omitted=1) := by omega

/-- An even component at an articulation requires at least a+1 labels. -/
theorem odd_articulation_component_size (a s e : ℤ)
    (he : 0 < e) (h : a*e+e ≤ s*e) :
    a+1 ≤ s := by
  by_contra hn
  have hs : s ≤ a := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (le_of_lt he)]

/-- The sole odd component and any even component exhaust all labels. -/
theorem odd_articulation_sizes (a o s : ℤ)
    (ho : a ≤ o) (hs : a+1 ≤ s) (ht : o+s ≤ 2*a+1)
    (hp : o%2=1) :
    o=a ∧ s=a+1 ∧ a%2=1 := by omega

/-- Every crossing low vertex has all high neighbors in U and no
non-high U neighbors. -/
theorem odd_articulation_low_budget (a d q j : ℤ)
    (hd : a ≤ d) (hq : q=d) (hj : 0 ≤ j) (h : q+j=a) :
    d=a ∧ q=a ∧ j=0 := by omega

/-- The saturated balanced cut has the restricted even crossing degree. -/
theorem odd_articulation_crossing_budget (a e t : ℤ)
    (ha : a%2=1) (he : e%2=0) (hp : 0<e)
    (ht : t ≤ a+1) (hy : e+1 ≤ t) :
    2 ≤ e ∧ e ≤ a-1 := by omega

/-- Exact summed capacity forces pointwise equality on every label. -/
theorem odd_articulation_tight_sum {ι : Type*} [Fintype ι]
    (x y : ι → ℤ) (hp : ∀ i, x i ≤ y i)
    (hs : (∑ i, x i)=(∑ i, y i)) (i : ι) :
    x i=y i := by
  classical
  have hzero : (∑ j, (y j-x j))=0 := by
    rw [Finset.sum_sub_distrib, hs, sub_self]
  have hle : y i-x i ≤ (∑ j, (y j-x j)) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hp j)) (Finset.mem_univ i)
  have hi := hp i
  omega

end Erdos552

#print axioms Erdos552.odd_separator_barrier
#print axioms Erdos552.odd_articulation_component_size
#print axioms Erdos552.odd_articulation_sizes
#print axioms Erdos552.odd_articulation_low_budget
#print axioms Erdos552.odd_articulation_crossing_budget
#print axioms Erdos552.odd_articulation_tight_sum
