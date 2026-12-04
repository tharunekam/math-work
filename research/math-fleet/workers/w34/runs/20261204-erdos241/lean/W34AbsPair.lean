import Mathlib

open scoped BigOperators

namespace W34AbsPair

/-- The minimum of two nonnegative scalar coordinates is a positive kernel. -/
theorem minKernel_nonneg {ι : Type*} (s : Finset ι) (v w : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (v i) (v j) := by
  classical
  revert v
  refine Finset.strongInductionOn s ?_
  intro t ih v hv
  by_cases ht : t.Nonempty
  · obtain ⟨a, ha, hmin⟩ := t.exists_min_image v ht
    let u : ι → ℝ := fun i => v i - v a
    let F : ι → ι → ℝ := fun i j => w i * w j * min (u i) (u j)
    have hu : ∀ i ∈ t, 0 ≤ u i := by
      intro i hi
      exact sub_nonneg.mpr (hmin i hi)
    have hua : u a = 0 := sub_self _
    have hz : ∀ i ∈ t, F a i = 0 ∧ F i a = 0 := by
      intro i hi
      constructor
      · simp [F, hua, min_eq_left (hu i hi)]
      · simp [F, hua, min_eq_right (hu i hi)]
    have hrest : 0 ≤ ∑ i ∈ t, ∑ j ∈ t, F i j := by
      calc
        0 ≤ ∑ i ∈ t.erase a, ∑ j ∈ t.erase a, F i j :=
          ih (t.erase a) (Finset.erase_ssubset ha) u
            (fun i hi => hu i (Finset.mem_of_mem_erase hi))
        _ = ∑ i ∈ t.erase a, ∑ j ∈ t, F i j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Finset.sum_erase t (f := F i) (hz i (Finset.mem_of_mem_erase hi)).2
        _ = ∑ i ∈ t, ∑ j ∈ t, F i j := by
          apply Finset.sum_erase
          exact Finset.sum_eq_zero fun j hj => (hz j hj).1
    have hsplit (i j : ι) :
        w i * w j * min (v i) (v j) = v a * (w i * w j) + F i j := by
      rcases le_total (v i) (v j) with h | h
      · have huij : u i ≤ u j := sub_le_sub_right h _
        simp only [F, min_eq_left h, min_eq_left huij, u]
        ring
      · have huji : u j ≤ u i := sub_le_sub_right h _
        simp only [F, min_eq_right h, min_eq_right huji, u]
        ring
    have hfac : (∑ i ∈ t, ∑ j ∈ t, v a * (w i * w j)) =
        v a * (∑ i ∈ t, w i) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    have heq : (∑ i ∈ t, ∑ j ∈ t, w i * w j * min (v i) (v j)) =
        v a * (∑ i ∈ t, w i) ^ 2 + ∑ i ∈ t, ∑ j ∈ t, F i j := by
      simp_rw [hsplit]
      simp only [Finset.sum_add_distrib, hfac]
    rw [heq]
    exact add_nonneg (mul_nonneg (hv a ha) (sq_nonneg _)) hrest
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [he]

set_option maxHeartbeats 2000000 in
/-- The sign at zero may be chosen positive in this identity. -/
theorem abs_add_sub_abs_sub (x y : ℝ) :
    |x+y| - |x-y| =
      2 * (((if 0 ≤ x then (1 : ℝ) else -1) *
        (if 0 ≤ y then (1 : ℝ) else -1)) * min |x| |y|) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [hx, hy, if_true, if_false, abs_eq_max_neg, min_def, max_def] <;>
    split_ifs <;> linarith

/-- For two independent uniform draws from a finite family, the sum
has at least as large a mean absolute value as the difference. -/
theorem sum_abs_sub_le_sum_abs_add {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, |x i - x j|) ≤ ∑ i ∈ s, ∑ j ∈ s, |x i + x j| := by
  classical
  let w : ι → ℝ := fun i => if 0 ≤ x i then 1 else -1
  have h := minKernel_nonneg s (fun i => |x i|) w (fun i _ => abs_nonneg _)
  have heq : (∑ i ∈ s, ∑ j ∈ s, |x i + x j|) - (∑ i ∈ s, ∑ j ∈ s, |x i - x j|) =
      2 * ∑ i ∈ s, ∑ j ∈ s, w i * w j * min |x i| |x j| := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact abs_add_sub_abs_sub (x i) (x j)
  linarith

/-- The double absolute pair-sum dominates cardinality times the first absolute moment. -/
theorem card_mul_sum_abs_le_double_sum_abs_add {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (s.card : ℝ) * (∑ i ∈ s, |x i|) ≤ ∑ i ∈ s, ∑ j ∈ s, |x i + x j| := by
  have htri (i j : ι) : 2 * |x i| ≤ |x i + x j| + |x i - x j| := by
    calc
      2 * |x i| = |(x i + x j) + (x i - x j)| := by
        rw [show (x i + x j) + (x i - x j) = 2 * x i by ring, abs_mul]
        norm_num
      _ ≤ _ := abs_add_le _ _
  have hall : (∑ i ∈ s, ∑ _j ∈ s, 2 * |x i|) ≤
      ∑ i ∈ s, ∑ j ∈ s, (|x i + x j| + |x i - x j|) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => htri i j
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hall
  have hdiff := sum_abs_sub_le_sum_abs_add s x
  nlinarith

/-- The same estimate with identical index pairs removed. Subtraction is in the reals. -/
theorem card_sub_two_mul_sum_abs_le_offDiag {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ((s.card : ℝ) - 2) * (∑ i ∈ s, |x i|) ≤
      ∑ p ∈ s.offDiag, |x p.1 + x p.2| := by
  classical
  let f : ι × ι → ℝ := fun p => |x p.1 + x p.2|
  have hdiag : (∑ p ∈ s.diag, f p) = 2 * (∑ i ∈ s, |x i|) := by
    rw [Finset.diag, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change |x i + x i| = 2 * |x i|
    rw [← two_mul, abs_mul]
    norm_num
  have h : (s.card : ℝ) * (∑ i ∈ s, |x i|) ≤ ∑ p ∈ s ×ˢ s, f p := by
    rw [Finset.sum_product]
    exact card_mul_sum_abs_le_double_sum_abs_add s x
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s), hdiag] at h
  change ((s.card : ℝ) - 2) * (∑ i ∈ s, |x i|) ≤ ∑ p ∈ s.offDiag, f p
  linarith

end W34AbsPair
