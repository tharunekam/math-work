import Mathlib

/-!
# A partial correlation matrix without a positive semidefinite completion

The rows of the order-eight Walsh matrix specify the cross covariances. The
eight test vectors have left block (2I) and right block (-H). Their Gram
matrix determines the sum of the associated quadratic forms, including the
cancellation of all unspecified entries in both diagonal blocks.
-/

namespace MO516934

open scoped BigOperators

abbrev Vertex := Fin 8 ⊕ Fin 8

def walshSign : Fin 8 → Fin 8 → ℤ :=
  ![![1,  1,  1,  1,  1,  1,  1,  1],
    ![1, -1,  1, -1,  1, -1,  1, -1],
    ![1,  1, -1, -1,  1,  1, -1, -1],
    ![1, -1, -1,  1,  1, -1, -1,  1],
    ![1,  1,  1,  1, -1, -1, -1, -1],
    ![1, -1,  1, -1, -1,  1, -1,  1],
    ![1,  1, -1, -1, -1, -1,  1,  1],
    ![1, -1, -1,  1, -1,  1,  1, -1]]

def walsh (i j : Fin 8) : ℝ := walshSign i j

theorem walshSign_unit : ∀ i j, walshSign i j = 1 ∨ walshSign i j = -1 := by
  decide

theorem abs_walsh (i j : Fin 8) : |walsh i j| = 1 := by
  rcases walshSign_unit i j with h | h <;> norm_num [walsh, h]

private def coefficient (i : Fin 8) : Vertex → ℤ :=
  Sum.elim (fun j => if j = i then 2 else 0) (fun j => -walshSign i j)

private def gram (u v : Vertex) : ℤ :=
  ∑ i : Fin 8, coefficient i u * coefficient i v

set_option maxRecDepth 10000 in
private theorem gramBlocks :
    (∀ i j : Fin 8, gram (.inl i) (.inl j) = if j = i then 4 else 0) ∧
    (∀ i j : Fin 8, gram (.inr i) (.inr j) = if j = i then 8 else 0) ∧
    (∀ i j : Fin 8, gram (.inl i) (.inr j) = -2 * walshSign i j) ∧
    (∀ i j : Fin 8, gram (.inr j) (.inl i) = -2 * walshSign i j) := by
  decide

/-- The sixteen unit variances and sixty-four cross covariances alone
contradict nonnegativity of all quadratic forms. -/
theorem noCompletion (K : Vertex → Vertex → ℝ)
    (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ u, K u u = 1)
    (hcross : ∀ i j : Fin 8, K (.inl i) (.inr j) = walsh i j / 2)
    (hpsd : ∀ w : Vertex → ℝ, 0 ≤ ∑ u, ∑ v, w u * K u v * w v) : False := by
  classical
  obtain ⟨hLL, hRR, hLR, hRL⟩ := gramBlocks
  have leftBlock (i j : Fin 8) :
      (gram (.inl i) (.inl j) : ℝ) * K (.inl i) (.inl j) =
        if j = i then 4 else 0 := by
    by_cases h : j = i
    · subst j
      simp [hLL, hdiag]
    · simp [hLL, h]
  have rightBlock (i j : Fin 8) :
      (gram (.inr i) (.inr j) : ℝ) * K (.inr i) (.inr j) =
        if j = i then 8 else 0 := by
    by_cases h : j = i
    · subst j
      simp [hRR, hdiag]
    · simp [hRR, h]
  have crossBlock (i j : Fin 8) :
      (gram (.inl i) (.inr j) : ℝ) * K (.inl i) (.inr j) = -1 := by
    rcases walshSign_unit i j with h | h <;> norm_num [hLR, hcross, walsh, h]
  have reverseBlock (i j : Fin 8) :
      (gram (.inr j) (.inl i) : ℝ) * K (.inr j) (.inl i) = -1 := by
    rw [hsymm (.inr j) (.inl i), hRL, ← hLR]
    exact crossBlock i j
  have total : (∑ u : Vertex, ∑ v : Vertex, (gram u v : ℝ) * K u v) = -32 := by
    simp only [Fintype.sum_sum_type, leftBlock, rightBlock, crossBlock, reverseBlock]
    norm_num
  have collect (u v : Vertex) :
      (∑ i : Fin 8, (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ)) =
        (gram u v : ℝ) * K u v := by
    unfold gram
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have nonnegative :
      0 ≤ ∑ i : Fin 8, ∑ u : Vertex, ∑ v : Vertex,
        (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ) :=
    Finset.sum_nonneg fun i _ => hpsd (fun u => (coefficient i u : ℝ))
  have regroup :
      (∑ i : Fin 8, ∑ u : Vertex, ∑ v : Vertex,
        (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ)) =
        ∑ u : Vertex, ∑ v : Vertex, (gram u v : ℝ) * K u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => collect u v)
  rw [regroup, total] at nonnegative
  norm_num at nonnegative

end MO516934
