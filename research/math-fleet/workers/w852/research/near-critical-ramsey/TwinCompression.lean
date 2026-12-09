import Mathlib

/-!
Averaging over ordered distinct twin representatives, the rank certificates
for compression and replication, and the scalar multipartite optimization.
-/

namespace TwinCompression

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def offSum (f : I → I → ℝ) : ℝ :=
  ∑ i : I, ∑ j : I, if i = j then 0 else f i j

theorem off_add (f g : I → I → ℝ) :
    offSum (fun i j ↦ f i j + g i j) = offSum f + offSum g := by
  have one (i j : I) :
      (if i = j then 0 else f i j + g i j) =
        (if i = j then 0 else f i j) + (if i = j then 0 else g i j) := by
    by_cases h : i = j <;> simp [h]
  simp only [offSum, one, sum_add_distrib]

theorem off_scale (a : ℝ) (f : I → I → ℝ) :
    offSum (fun i j ↦ a * f i j) = a * offSum f := by
  have one (i j : I) :
      (if i = j then 0 else a * f i j) = a * (if i = j then 0 else f i j) := by
    by_cases h : i = j <;> simp [h]
  simp only [offSum, one, mul_sum]

theorem off_swap (f : I → I → ℝ) :
    offSum (fun i j ↦ f j i) = offSum f := by
  unfold offSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem off_left (f : I → ℝ) :
    offSum (fun i _ ↦ f i) = ((Fintype.card I : ℝ) - 1) * ∑ i, f i := by
  have one (i j : I) :
      (if i = j then (0 : ℝ) else f i) = f i - (if i = j then f i else 0) := by
    by_cases h : i = j <;> simp [h]
  have row (i : I) :
      (∑ j : I, if i = j then (0 : ℝ) else f i) =
        ((Fintype.card I : ℝ) - 1) * f i := by
    simp_rw [one]
    simp [sum_sub_distrib] <;> ring
  simp only [offSum, row, mul_sum]

theorem off_right (f : I → ℝ) :
    offSum (fun _ j ↦ f j) = ((Fintype.card I : ℝ) - 1) * ∑ i, f i :=
  (off_swap (fun i _ ↦ f i)).trans (off_left f)

theorem compression_balance (outside : ℝ) (row col : I → ℝ) (within : I → I → ℝ) :
    let n : ℝ := Fintype.card I
    offSum (fun i j ↦ outside + n * row i + n * col j + n * (n - 1) * within i j) =
      offSum (fun _ _ : I ↦ outside + (∑ i, row i) + (∑ i, col i) + offSum within) := by
  dsimp only
  rw [off_add, off_add, off_add, off_scale, off_scale, off_scale, off_left row, off_right col]
  rw [off_left (fun _ : I ↦ outside),
    off_left (fun _ : I ↦ outside + (∑ i, row i) + (∑ i, col i) + offSum within)]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem exists_affordable (distinct : ∃ i j : I, i ≠ j) (score : I → I → ℝ) (bound : ℝ)
    (average : offSum score = offSum (fun _ _ : I ↦ bound)) :
    ∃ i j : I, i ≠ j ∧ score i j ≤ bound := by
  by_contra h
  have hstrict (i j : I) (hne : i ≠ j) : bound < score i j := by
    by_contra! hc
    exact h ⟨i, j, hne, hc⟩
  obtain ⟨a, b, hab⟩ := distinct
  have nn (i j : I) : 0 ≤ (if i = j then (0 : ℝ) else score i j - bound) := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [if_neg hij]
      exact sub_nonneg.mpr (hstrict i j hij).le
  have pos : 0 < offSum (fun i j ↦ score i j - bound) := by
    unfold offSum
    apply Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ nn i j)
    refine ⟨a, mem_univ _, ?_⟩
    apply Finset.sum_pos' (fun j _ ↦ nn a j)
    refine ⟨b, mem_univ _, ?_⟩
    simpa [hab] using sub_pos.mpr (hstrict a b hab)
  have split := off_add score (fun _ _ : I ↦ -bound)
  have neg := off_scale (-1) (fun _ _ : I ↦ bound)
  simp only [neg_one_mul] at neg
  simp only [← sub_eq_add_neg] at split
  linarith

theorem choose_representatives (distinct : ∃ i j : I, i ≠ j) (outside : ℝ)
    (row col : I → ℝ) (within : I → I → ℝ) :
    let n : ℝ := Fintype.card I
    ∃ i j : I, i ≠ j ∧ outside + n * row i + n * col j + n * (n - 1) * within i j ≤
      outside + (∑ i, row i) + (∑ i, col i) + offSum within := by
  exact exists_affordable distinct _ _ (compression_balance outside row col within)

variable {K Q V : Type*} [Field K] [Fintype Q] [Fintype V]

theorem rank_replicate (B : Matrix Q Q K) (p : V → Q) (choose : Q → V)
    (rightInv : ∀ i, p (choose i) = i) : (B.submatrix p p).rank = B.rank := by
  have recover : (B.submatrix p p).submatrix choose choose = B := by
    ext i j
    change B (p (choose i)) (p (choose j)) = B i j
    rw [rightInv i, rightInv j]
  apply le_antisymm (B.rank_submatrix_le p p)
  have bound := (B.submatrix p p).rank_submatrix_le choose choose
  rwa [recover] at bound

theorem rank_of_prescribed_representatives (B : Matrix Q Q K) (M : Matrix V V K)
    (rows cols : Q → V) (prescribed : ∀ i j, M (rows i) (cols j) = B i j) :
    B.rank ≤ M.rank := by
  have recovers : M.submatrix rows cols = B := by
    ext i j
    exact prescribed i j
  rw [← recovers]
  exact M.rank_submatrix_le rows cols

/-- Exact zero-error fitting with arbitrary nonempty classes and free vertex diagonals.
The quotient is constrained exactly at ordered class pairs realized by distinct vertices. -/
theorem zero_error_budget (p : V → Q) (onto : Function.Surjective p)
    (T : Matrix Q Q K) (k : ℕ) :
    (∃ M : Matrix V V K, M.rank ≤ k ∧
      ∀ u v : V, u ≠ v → M u v = T (p u) (p v)) ↔
    (∃ B : Matrix Q Q K, B.rank ≤ k ∧
      ∀ u v : V, u ≠ v → B (p u) (p v) = T (p u) (p v)) := by
  classical
  let two (i : Q) : Prop := ∃ u v : V, p u = i ∧ p v = i ∧ u ≠ v
  have pair_exists (i : Q) :
      ∃ x : V × V, p x.1 = i ∧ p x.2 = i ∧ (two i → x.1 ≠ x.2) := by
    by_cases h : two i
    · obtain ⟨u, v, hu, hv, hne⟩ := h
      exact ⟨(u, v), hu, hv, fun _ ↦ hne⟩
    · obtain ⟨u, hu⟩ := onto i
      exact ⟨(u, u), hu, hu, fun htwo ↦ (h htwo).elim⟩
  let rep (i : Q) : V × V := Classical.choose (pair_exists i)
  have good (i : Q) : p (rep i).1 = i ∧ p (rep i).2 = i ∧ (two i → (rep i).1 ≠ (rep i).2) :=
    Classical.choose_spec (pair_exists i)
  constructor
  · rintro ⟨M, budget, fits⟩
    refine ⟨M.submatrix (fun i ↦ (rep i).1) (fun j ↦ (rep j).2),
      le_trans (M.rank_submatrix_le _ _) budget, ?_⟩
    intro u v huv
    have hne : (rep (p u)).1 ≠ (rep (p v)).2 := by
      by_cases eqc : p u = p v
      · rw [eqc]
        exact (good (p v)).2.2 ⟨u, v, eqc, rfl, huv⟩
      · intro he
        apply eqc
        exact (good (p u)).1.symm.trans ((congrArg p he).trans (good (p v)).2.1)
    change M (rep (p u)).1 (rep (p v)).2 = T (p u) (p v)
    rw [fits _ _ hne, (good (p u)).1, (good (p v)).2.1]
  · rintro ⟨B, budget, fits⟩
    exact ⟨B.submatrix p p, le_trans (B.rank_submatrix_le p p) budget, fits⟩

def twiceCost (A b x : ℤ) : ℤ := x * (x - 1) + 2 * A * (b - x)

theorem consecutive_cost (A b x : ℤ) :
    twiceCost A b (x + 1) - twiceCost A b x = 2 * (x - A) := by
  unfold twiceCost
  ring

theorem unbounded_optimum (A b x : ℤ) : twiceCost A b A ≤ twiceCost A b x := by
  have nonneg : 0 ≤ (x - A) * (x - A - 1) := by
    by_cases h : x ≤ A
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  unfold twiceCost
  nlinarith

theorem clipped_optimum (A b x : ℤ) (hxb : x ≤ b) :
    twiceCost A b (min A b) ≤ twiceCost A b x := by
  by_cases h : A ≤ b
  · rw [min_eq_left h]
    exact unbounded_optimum A b x
  · rw [min_eq_right (by omega : b ≤ A)]
    have nonneg : 0 ≤ (b - x) * (2 * A + 1 - x - b) := mul_nonneg (by omega) (by omega)
    unfold twiceCost
    nlinarith

/-- Twice the two whole-part candidate costs obey the sharp bound, even before
adding the same nonnegative outside error to all objectives. -/
theorem sharp_multipartite_bound (A b : ℤ) (hA : 1 ≤ A) (hb : A ≤ b) :
    (3 * A + 1) * min (b * (b - 1)) (2 * A * b) ≤
      (4 * A + 2) * (A * (2 * b - A - 1)) := by
  have coeff : 0 ≤ 3 * A + 1 := by omega
  by_cases h : b ≤ 2 * A + 1
  · have p := mul_nonneg (show 0 ≤ 2 * A + 1 - b by omega)
        (show 0 ≤ (3 * A + 1) * b - 2 * A * (A + 1) by
          have q := mul_nonneg coeff (show 0 ≤ b - A by omega)
          have r := mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ A - 1 by omega)
          nlinarith only [q, r])
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) coeff)
    nlinarith only [p]
  · have p := mul_nonneg (mul_nonneg (show 0 ≤ 2 * A by omega) (show 0 ≤ A + 1 by omega))
        (show 0 ≤ b - 2 * A - 1 by omega)
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) coeff)
    nlinarith only [p]

theorem sharp_split_equality (A : ℤ) :
    let b := 2 * A + 1
    (3 * A + 1) * (2 * A * b) = (4 * A + 2) * (A * (2 * b - A - 1)) := by
  dsimp only
  ring

end TwinCompression
