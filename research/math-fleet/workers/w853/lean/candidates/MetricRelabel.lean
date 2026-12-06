import OMAStatements.S_oeis_a085807

open OMA.S_oeis_a085807
open scoped BigOperators

namespace MathFleet.W853

private theorem permanent_relabel_le {n : ℕ} (M R : Matrix (Fin n) (Fin n) ℤ)
    (e : Equiv.Perm (Fin n)) (h0 : ∀ i j, 0 ≤ M i j)
    (h : ∀ i j, M i j ≤ R (e i) (e j)) : matrixPerm M ≤ matrixPerm R := by
  classical
  unfold matrixPerm
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, R (e i) (e (σ i)) := by
      apply Finset.sum_le_sum
      intro σ _
      exact Finset.prod_le_prod (fun i _ => h0 i (σ i)) (fun i _ => h i (σ i))
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ j : Fin n, R j (e.permCongr σ j) := by
      apply Finset.sum_congr rfl
      intro σ _
      simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using
        Equiv.prod_comp e (fun j => R j (e.permCongr σ j))
    _ = _ := Equiv.sum_comp e.permCongr (fun τ => ∏ j : Fin n, R j (τ j))

/-- A vertex relabeling which contracts every distance after the prescribed
band permutation certifies the entire integer-valued permanent inequality. -/
theorem metric_relabel : ∀ (n : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
    (∀ i j : Fin n, Int.natAbs (((e i).val : ℤ) - ((e j).val : ℤ)) ≤
       f (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))) →
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  intro n f e h
  unfold a
  apply permanent_relabel_le _ _ e.symm
  · intro i j
    change (0 : ℤ) ≤ (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℤ)
    positivity
  · intro i j
    have hd := h (e.symm i) (e.symm j)
    simp only [Equiv.apply_symm_apply] at hd
    change (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℤ) ≤
      (f (Int.natAbs (((e.symm i).val : ℤ) - ((e.symm j).val : ℤ))) : ℤ)
    exact_mod_cast hd

end MathFleet.W853
