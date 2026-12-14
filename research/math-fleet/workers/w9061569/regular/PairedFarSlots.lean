import Mathlib

namespace Erdos552

theorem paired_far_integer_average (x : ℤ) :
    x * (x - 1) + (x + 1) * x = 2 * x ^ 2 := by ring

theorem paired_far_mixed_square (x y : ℤ) (h : x - y = 1 ∨ x - y = -1) :
    1 ≤ x ^ 2 + y ^ 2 := by
  have hsq : (x-y)^2 = 1 := by
    rcases h with h | h <;> rw [h] <;> norm_num
  have htwo : 1 ≤ 2 * (x^2 + y^2) := by
    nlinarith [sq_nonneg (x+y)]
  omega

theorem paired_far_shift_difference (x y gu gv ku kv bu bv : ℤ)
    (hxy : x-y = gu-gv+bu-bv) (hcenter : gu+ku = gv+kv) :
    (x-kv)-(y-ku) = bu-bv := by linarith

theorem paired_far_sum_average {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    (∑ i ∈ s, x i * (x i - 1)) + (∑ i ∈ s, (x i + 1) * x i) =
      2 * ∑ i ∈ s, (x i)^2 := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact paired_far_integer_average (x i)

theorem paired_far_pair_sum {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (mixed : ι → Bool)
    (h : ∀ i ∈ s, mixed i = true → x i-y i = 1 ∨ x i-y i = -1) :
    (∑ i ∈ s, if mixed i then (1 : ℤ) else 0) ≤
      ∑ i ∈ s, ((x i)^2+(y i)^2) := by
  apply Finset.sum_le_sum
  intro i hi
  cases hm : mixed i with
  | false => simp [hm]; positivity
  | true => simpa [hm] using paired_far_mixed_square (x i) (y i) (h i hi hm)

theorem paired_far_convex_cap (a t M K : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hM1 : a ≤ M) (hM2 : 1-a ≤ M) :
    2*M*(K+(a-t)^2+(a-t)-|a-t|) +
      (1-M)*(K+(a-t)^2+(a-t)-t*(1-t)) ≤
      (1+M)*(K+a-t)-(1-M)*(a^2+(1-2*a)*t) := by
  have hz : |a-t| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz2 : (a-t)^2 ≤ M*|a-t| := by
    calc
      (a-t)^2 = |a-t|^2 := by rw [sq_abs]
      _ ≤ M*|a-t| := by
        nlinarith [mul_nonneg (abs_nonneg (a-t)) (sub_nonneg.mpr hz)]
  calc
    _ = (1+M)*(K+a-t)-(1-M)*(a^2+(1-2*a)*t) +
        2*((a-t)^2-M*|a-t|) := by ring
    _ ≤ _ := by linarith

theorem paired_far_nearest_cap (t K : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (2/3 : ℝ)*(K+(1/2-t)^2+(1/2-t)-|1/2-t|) +
      (1/3 : ℝ)*(K+(1/2-t)^2+(1/2-t)-t*(1-t)) ≤ K+5/12-t := by
  have h := paired_far_convex_cap (1/2) t (1/2) K (by norm_num) (by norm_num)
    ht ht1 (by norm_num) (by norm_num)
  linarith

end Erdos552

#print axioms Erdos552.paired_far_integer_average
#print axioms Erdos552.paired_far_mixed_square
#print axioms Erdos552.paired_far_shift_difference
#print axioms Erdos552.paired_far_sum_average
#print axioms Erdos552.paired_far_pair_sum
#print axioms Erdos552.paired_far_convex_cap
#print axioms Erdos552.paired_far_nearest_cap
