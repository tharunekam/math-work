import OMAStatements.S_oeis_a085807

open scoped BigOperators

/-- The normalized column cofactor correction has mean minus the squared column norm.
This is the centering identity for the first omitted minor in the path proof. -/
theorem MathFleet.W853.centered_column_cofactor {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (columnSum : (∑ i, S i j) = 1)
    (nonzero : (∑ σ : Equiv.Perm (Fin n), ∏ i, S i (σ i)) ≠ 0) :
    (∑ i, S i j *
      ((∑ σ : Equiv.Perm (Fin n), if σ i = j then
           ∏ k ∈ Finset.univ.erase i, S k (σ k) else 0) /
       (∑ σ : Equiv.Perm (Fin n), ∏ k, S k (σ k)) - 1 - S i j)) =
      -(∑ i, (S i j)^2) := by
  classical
  let p : ℝ := ∑ σ : Equiv.Perm (Fin n), ∏ i, S i (σ i)
  let c : Fin n → ℝ := fun i =>
    ∑ σ : Equiv.Perm (Fin n), if σ i = j then
      ∏ k ∈ Finset.univ.erase i, S k (σ k) else 0
  have expansion : (∑ i, S i j * c i) = p := by
    dsimp only [p, c]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp only [Equiv.apply_symm_apply, if_true]
      simpa only [Equiv.apply_symm_apply] using
        (Finset.mul_prod_erase Finset.univ (fun k => S k (σ k)) (Finset.mem_univ (σ.symm j)))
    · intro k _ different
      have h : σ k ≠ j := fun e =>
        different (σ.injective (e.trans (σ.apply_symm_apply j).symm))
      simp [h]
    · simp
  change (∑ i, S i j * (c i / p - 1 - S i j)) = _
  calc
    _ = (∑ i, S i j * c i) / p - (∑ i, S i j) - ∑ i, (S i j)^2 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [expansion, div_self nonzero, columnSum]; ring
