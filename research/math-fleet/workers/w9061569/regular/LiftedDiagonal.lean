import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos552

private theorem four_dvd_sq_sub_sq_of_two_dvd_sub (a b : ℤ) (h : 2 ∣ a - b) :
    4 ∣ a * a - b * b := by
  obtain ⟨k, hk⟩ := h
  have hab : a = b + 2 * k := by omega
  refine ⟨k * (b + k), ?_⟩
  rw [hab]
  ring

/-- The diagonal of a symmetric integral square is fixed modulo four by
the entrywise parities of its square root. The lift R need not be symmetric. -/
theorem four_dvd_diag_square_sub_row_squares {ι : Type*} [Fintype ι]
    (A R : Matrix ι ι ℤ) (hsymm : ∀ i j, A i j = A j i)
    (hpar : ∀ i j, 2 ∣ A i j - R i j) (i : ι) :
    4 ∣ (A * A) i i - ∑ j, R i j * R i j := by
  rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← hsymm i j]
  exact four_dvd_sq_sub_sq_of_two_dvd_sub _ _ (hpar i j)

/-- For a zero-one parity representative, the sum of the entries is the
Hamming weight of its row. A failed diagonal test rules out every symmetric
integral square root with these entry parities. -/
theorem no_symmetric_square_lifting_binary_of_bad_diagonal {ι : Type*} [Fintype ι]
    (M R : Matrix ι ι ℤ) (hbit : ∀ i j, R i j = 0 ∨ R i j = 1) (i : ι)
    (hbad : ¬ 4 ∣ M i i - ∑ j, R i j) :
    ¬ ∃ A : Matrix ι ι ℤ, (∀ u v, A u v = A v u) ∧
        A * A = M ∧ (∀ u v, 2 ∣ A u v - R u v) := by
  rintro ⟨A, hsymm, hsquare, hpar⟩
  have hid (j : ι) : R i j * R i j = R i j := by
    rcases hbit i j with h | h <;> simp [h]
  apply hbad
  simpa only [hsquare, hid] using four_dvd_diag_square_sub_row_squares A R hsymm hpar i

end Erdos552

#print axioms Erdos552.four_dvd_diag_square_sub_row_squares
#print axioms Erdos552.no_symmetric_square_lifting_binary_of_bad_diagonal
