import Mathlib

open scoped BigOperators

namespace Erdos552

/-- A vertex in a size-d leave clique has degree d in the small-hole band. -/
theorem bounded_hole_covered_degree (d h g : ℤ) (hd : 2 ≤ d)
    (hh : h < d - 1) (hg : d ≤ g)
    (hcount : (d - 1) * g + (d - 1) ≤ d * d + h - 1) : g = d := by
  by_contra hn
  have hg' : d + 1 ≤ g := by omega
  nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ g - d - 1 by omega)]

/-- Off-diagonal terms of a symmetric finite sum cancel in characteristic two. -/
theorem bounded_hole_diagonal_sum {ι : Type*} [DecidableEq ι]
    (F : ι → ι → ZMod 2) (hs : ∀ i j, F i j = F j i) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) = ∑ i ∈ s, F i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
    have hc : (∑ i ∈ s, F i a) = ∑ i ∈ s, F a i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hs i a
    rw [hc, ih]
    have hz : (∑ i ∈ s, F a i) + (∑ i ∈ s, F a i) = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    linear_combination hz

/-- On a hollow symmetric component the parity of the defect sum is
the parity of its order. -/
theorem bounded_hole_component_parity {ι : Type*} [Fintype ι]
    (F : ι → ι → ZMod 2) (bad : ι → ZMod 2)
    (hs : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0)
    (hr : ∀ i, (∑ j, F i j) = 1 + bad i) :
    (∑ i, bad i) = (Fintype.card ι : ZMod 2) := by
  classical
  have hz : (∑ i, ((1 : ZMod 2) + bad i)) = 0 := by
    simpa [hr, hd] using bounded_hole_diagonal_sum F hs (Finset.univ : Finset ι)
  have hsum : (Fintype.card ι : ZMod 2) + (∑ i, bad i) = 0 := by
    simpa [Finset.sum_add_distrib] using hz
  have htwo : (Fintype.card ι : ZMod 2) + (Fintype.card ι : ZMod 2) = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  linear_combination hsum - htwo

/-- An odd component with constant odd row parity is impossible. -/
theorem bounded_hole_no_clean_odd_component {ι : Type*} [Fintype ι]
    (F : ι → ι → ZMod 2) (hs : ∀ i j, F i j = F j i)
    (hd : ∀ i, F i i = 0) (hr : ∀ i, (∑ j, F i j) = 1)
    (ho : (Fintype.card ι : ZMod 2) = 1) : False := by
  have h := bounded_hole_component_parity F (fun _ => 0) hs hd (by simpa using hr)
  simp [ho] at h

/-- The doubled affine-line triangle profile exceeds the two-hole budget. -/
theorem two_hole_triangle_exclusion (d t : ℤ) (hd : 8 < d)
    (ht : 3 * t = d * (d - 2)) : 2 * d < t := by
  nlinarith [mul_pos (show 0 < d by omega) (show 0 < d - 8 by omega)]

/-- The packed-profile cut bound for zero, one, or two selected holes. -/
theorem two_hole_packed_margin (b k p e : ℤ) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    (he1 : e ≤ 2 * b) (he2 : e ≤ 2 * k + p) :
    e ≤ b * p + (2 - p) * k := by
  interval_cases p <;> norm_num at * <;> omega

end Erdos552

#print axioms Erdos552.bounded_hole_covered_degree
#print axioms Erdos552.bounded_hole_diagonal_sum
#print axioms Erdos552.bounded_hole_component_parity
#print axioms Erdos552.bounded_hole_no_clean_odd_component
#print axioms Erdos552.two_hole_triangle_exclusion
#print axioms Erdos552.two_hole_packed_margin
