import Mathlib

open scoped BigOperators

namespace Erdos552

/-- The even-cell candidate contradicts the hollow cube-diagonal identity. -/
theorem twin_cell_even_cube {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (F : ι → ι → ZMod 2) (c : ι → κ) (v : ι)
    (hrow : (∑ i, F v i) = 0)
    (hcell : (∑ i, F v i * (if c i = c v then 1 else 0)) = 1)
    (hsq : ∀ i, (∑ j, F i j * F j v) =
      1 + (if c i = c v then 1 else 0))
    (hcube : (∑ i, ∑ j, F v i * F i j * F j v) = 0) : False := by
  classical
  have h : (∑ i, ∑ j, F v i * F i j * F j v) = 1 := by
    calc
      (∑ i, ∑ j, F v i * F i j * F j v) =
          ∑ i, F v i * (∑ j, F i j * F j v) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i, F v i * (1 + (if c i = c v then 1 else 0)) := by
        simp_rw [hsq]
      _ = 1 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hrow, hcell, zero_add]
  have hbad : (0 : ZMod 2) = 1 := hcube.symm.trans h
  exact zero_ne_one hbad

theorem twin_cell_odd_group_matching (d a k m : ℤ)
    (hd : d=2*k+1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hpar : d-2-a=2*m) : a=1 := by
  omega

theorem twin_cell_trace_tail (d q u t : ℤ)
    (hq : q=d-1) (hu : u=q-(d-2))
    (htrace : d+u+t=0) : t=-(d+1) := by
  omega

theorem twin_cell_square_trace_impossible (s m : ℤ)
    (hs : 2 ≤ s) (h : s*m=-(s^2+1)) : False := by
  have h1 : s*(m+s) = -1 := by nlinarith only [h]
  by_cases hpos : 0 ≤ m+s
  · have hp := mul_nonneg (show 0 ≤ s by omega) hpos
    linarith
  · have hn : m+s ≤ -1 := by omega
    have hp := mul_nonneg (show 0 ≤ s by omega)
      (show 0 ≤ -1-(m+s) by omega)
    nlinarith only [hp,h1,hs]

end Erdos552

#print axioms Erdos552.twin_cell_even_cube
#print axioms Erdos552.twin_cell_odd_group_matching
#print axioms Erdos552.twin_cell_trace_tail
#print axioms Erdos552.twin_cell_square_trace_impossible
