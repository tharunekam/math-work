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

/-- Among two-level symmetric Toeplitz matrices with zero diagonal and one raised
distance band, putting the raised band at the largest distance minimizes the
registered permanent in every dimension. -/
theorem single_raised_distance :
    ∀ (n q base high : ℕ), 0 < q → q ≤ n + 1 → base ≤ high →
    matrixPerm (toeplitzMatrix (n+2) (fun d => if d=0 then 0 else if d=n+1 then high else base)) ≤
      matrixPerm (toeplitzMatrix (n+2) (fun d => if d=0 then 0 else if d=q then high else base)) := by
  intro n q base high hq uq hbase
  let o : Fin (n+2) := ⟨0, by omega⟩
  let z : Fin (n+2) := ⟨n+1, by omega⟩
  let t : Fin (n+2) := ⟨q, by omega⟩
  let e := Equiv.swap z t
  have eo : e o = o := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro eq
      have := congrArg Fin.val eq
      dsimp [o,z] at this
      omega
    · intro eq
      have := congrArg Fin.val eq
      dsimp [o,t] at this
      omega
  have ez : e z = t := Equiv.swap_apply_left z t
  let D (i j : Fin (n+2)) := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
  have diag (i j : Fin (n+2)) : D i j = 0 ↔ i=j := by
    simp [D, Fin.ext_iff]
  have outer (i j : Fin (n+2)) (h : D i j = n+1) :
      (i=o ∧ j=z) ∨ (i=z ∧ j=o) := by
    have hi := i.isLt
    have hj := j.isLt
    rcases Int.natAbs_eq ((i.val : ℤ) - (j.val : ℤ)) with hs | hs <;>
      simp only [D] at h <;>
      simp only [Fin.ext_iff, o, z] <;> omega
  have newband (i j : Fin (n+2)) (h : D i j = n+1) : D (e i) (e j) = q := by
    rcases outer i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [eo, ez] <;> simp [D,o,t]
  apply permanent_relabel_le _ _ e
  · intro i j
    unfold toeplitzMatrix
    positivity
  · intro i j
    change ((if D i j = 0 then 0 else if D i j = n+1 then high else base : ℕ) : ℤ) ≤
      ((if D (e i) (e j) = 0 then 0 else if D (e i) (e j) = q then high else base : ℕ) : ℤ)
    by_cases eq : i=j
    · subst j
      simp [D]
    · have h0 := (diag i j).not.mpr eq
      have h1 := (diag (e i) (e j)).not.mpr (fun h => eq (e.injective h))
      rw [if_neg h0, if_neg h1]
      by_cases far : D i j = n+1
      · rw [if_pos far, if_pos (newband i j far)]
      · rw [if_neg far]
        split_ifs <;> exact_mod_cast (by first | exact hbase | exact le_rfl : base ≤ _)

end MathFleet.W853
