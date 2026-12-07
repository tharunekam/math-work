import Mathlib

namespace MathFleet.W853

private def initialSegmentBit (k i : ℕ) : ℝ := if k < i then 1 else 0

private theorem sum_initialSegmentBit (n i : ℕ) (hi : i ≤ n) :
    (∑ k ∈ Finset.range n, initialSegmentBit k i) = (i : ℝ) := by
  classical
  have hfilter : (Finset.range n).filter (fun k => k < i) = Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  unfold initialSegmentBit
  rw [← Finset.sum_filter, hfilter]
  simp

private theorem distance_cut_sum_of_le (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    (∑ k ∈ Finset.range n, (initialSegmentBit k i - initialSegmentBit k j)^2) =
      |(i : ℝ) - j| := by
  have hterm (k : ℕ) :
      (initialSegmentBit k i - initialSegmentBit k j)^2 =
        initialSegmentBit k j - initialSegmentBit k i := by
    by_cases hi : k < i
    · have hj' : k < j := lt_of_lt_of_le hi hij
      simp [initialSegmentBit, hi, hj']
    · by_cases hj' : k < j <;> norm_num [initialSegmentBit, hi, hj']
  have hreal : (i : ℝ) ≤ j := by exact_mod_cast hij
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sum_initialSegmentBit n j hj,
    sum_initialSegmentBit n i (le_trans hij hj), abs_of_nonpos (sub_nonpos.mpr hreal)]
  ring

private theorem distance_cut_sum (n : ℕ) (i j : Fin n) :
    (∑ k ∈ Finset.range n,
      (initialSegmentBit k i.val - initialSegmentBit k j.val)^2) =
      |(i.val : ℝ) - j.val| := by
  rcases le_total i.val j.val with hij | hji
  · exact distance_cut_sum_of_le n i.val j.val hij (Nat.le_of_lt j.isLt)
  · calc
      _ = ∑ k ∈ Finset.range n,
          (initialSegmentBit k j.val - initialSegmentBit k i.val)^2 := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = |(j.val : ℝ) - i.val| :=
        distance_cut_sum_of_le n j.val i.val hji (Nat.le_of_lt i.isLt)
      _ = _ := abs_sub_comm _ _

/-- The squared distance along one coordinate is conditionally negative. -/
private theorem one_coordinate_sum {n : ℕ} (y v : Fin n → ℝ)
    (hy : ∑ i, y i = 0) :
    (∑ i, ∑ j, y i * y j * (v i - v j)^2) =
      -2 * (∑ i, y i * v i)^2 := by
  classical
  let second := ∑ j, y j * (v j)^2
  let first := ∑ j, y j * v j
  have inner_sum (i : Fin n) :
      (∑ j, y i * y j * (v i - v j)^2) =
        y i * (v i)^2 * (∑ j, y j) + y i * second - (2 * (y i * v i)) * first := by
    dsimp only [second, first]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i, (y i * second - (y i * v i) * (2 * first)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum, hy]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hy]
      dsimp only [first]
      ring

/-- The ordinary distance matrix on a finite path has a negative quadratic
form on the zero-sum subspace. The certificate gives every squared cut term. -/
theorem path_distance_quadratic_identity (n : ℕ) (y : Fin n → ℝ)
    (hy : ∑ i, y i = 0) :
    (∑ i, ∑ j, y i * y j * |(i.val : ℝ) - j.val|) =
      -2 * ∑ k ∈ Finset.range n, (∑ i, y i * (if k < i.val then 1 else 0))^2 := by
  classical
  let v (k : ℕ) (i : Fin n) := initialSegmentBit k i.val
  calc
    _ = ∑ i, ∑ j, ∑ k ∈ Finset.range n, y i * y j * (v k i - v k j)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← distance_cut_sum n i j, Finset.mul_sum] <;> rfl
    _ = ∑ i, ∑ k ∈ Finset.range n, ∑ j, y i * y j * (v k i - v k j)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.range n, ∑ i, ∑ j, y i * y j * (v k i - v k j)^2 :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [one_coordinate_sum y _ hy]
      rw [Finset.mul_sum] <;> rfl

end MathFleet.W853
