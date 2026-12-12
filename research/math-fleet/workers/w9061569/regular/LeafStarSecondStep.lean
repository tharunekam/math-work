import Mathlib

namespace Erdos552

theorem leaf_star_second_step_pair_error (x y : ℝ)
    (hy : y = 1 ∨ y = 3) :
    |x*(x-1)-y*(y-1)| ≤ (x-y)^2+5*|x-y| := by
  have he : x*(x-1)-y*(y-1) = (x-y)^2+(2*y-1)*(x-y) := by ring
  have hy' : |2*y-1| ≤ 5 := by
    rcases hy with rfl | rfl <;> norm_num
  rw [he]
  calc
    |(x-y)^2+(2*y-1)*(x-y)| ≤ |(x-y)^2|+|(2*y-1)*(x-y)| :=
      abs_add_le _ _
    _ = (x-y)^2+|2*y-1| * |x-y| := by
      rw [abs_of_nonneg (sq_nonneg (x-y)), abs_mul]
    _ ≤ (x-y)^2+5*|x-y| :=
      add_le_add_left (mul_le_mul_of_nonneg_right hy' (abs_nonneg (x-y))) _

open scoped BigOperators in
theorem leaf_star_second_step_pair_sum {ι : Type*} (T : Finset ι)
    (x y : ι → ℝ) (hy : ∀ i ∈ T, y i = 1 ∨ y i = 3) :
    (∑ i ∈ T, x i*(x i-1)) ≤
      (∑ i ∈ T, y i*(y i-1)) + (∑ i ∈ T, (x i-y i)^2) +
        5*(∑ i ∈ T, |x i-y i|) := by
  have h : ∀ i ∈ T, x i*(x i-1) ≤
      y i*(y i-1)+(x i-y i)^2+5*|x i-y i| := by
    intro i hi
    have h1 := leaf_star_second_step_pair_error (x i) (y i) (hy i hi)
    have h2 := le_abs_self (x i*(x i-1)-y i*(y i-1))
    linarith
  calc
    (∑ i ∈ T, x i*(x i-1)) ≤
      ∑ i ∈ T, (y i*(y i-1)+(x i-y i)^2+5*|x i-y i|) :=
      Finset.sum_le_sum h
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem leaf_star_second_step_leftover (s ell a k : ℝ)
    (h1 : a ≤ s) (h2 : ell+s = k) : ell-a ≤ k-2*a := by linarith

open scoped BigOperators in
theorem leaf_star_second_step_center_sum {ι : Type*} (T : Finset ι)
    (a ell low : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ T, ell i-a i ≤ d*low i+(d/2+1-2*a i)) :
    (∑ i ∈ T, (ell i-a i)) ≤ d*(∑ i ∈ T, low i) +
      (∑ i ∈ T, (d/2+1-2*a i)) := by
  calc
    (∑ i ∈ T, (ell i-a i)) ≤ ∑ i ∈ T, (d*low i+(d/2+1-2*a i)) :=
      Finset.sum_le_sum h
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem leaf_star_second_step_low_mass (d N t low covered missing : ℝ)
    (hcount : t*(t-1) ≥ 399*N/100) (hcovered : covered ≤ 301*N/100)
    (hledger : missing = t*(t-1)-covered)
    (hbudget : missing ≤ d*low+N/100) :
    97*N ≤ 100*d*low := by linarith

end Erdos552

#print axioms Erdos552.leaf_star_second_step_pair_error
#print axioms Erdos552.leaf_star_second_step_pair_sum
#print axioms Erdos552.leaf_star_second_step_leftover
#print axioms Erdos552.leaf_star_second_step_center_sum
#print axioms Erdos552.leaf_star_second_step_low_mass
