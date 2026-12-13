import Mathlib

namespace Erdos552

open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem binary_square (x : ZMod 2) : x * x = x :=
  (show ∀ y : ZMod 2, y * y = y by decide) x

private theorem binary_double (x : ZMod 2) : x + x = 0 :=
  (show ∀ y : ZMod 2, y + y = 0 by decide) x

theorem parity_spectrum_form_zero (A : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (v : ι → ZMod 2) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, v i * A i j * v j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : (∑ j ∈ s, v a * A a j * v j) =
        (∑ j ∈ s, v j * A j a * v a) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hA a j]
      ring
    simp only [Finset.sum_insert ha, hD a, mul_zero, zero_mul, zero_add,
      Finset.sum_add_distrib, ih, add_zero]
    rw [hc]
    exact binary_double _

theorem parity_spectrum_square_diag (B : Matrix ι ι (ZMod 2))
    (hB : ∀ i j, B i j = B j i) (i : ι) :
    (B * B) i i = ∑ j, B i j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hB j i]
  exact binary_square _

theorem parity_spectrum_sandwich_diag (A B : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (hB : ∀ i j, B i j = B j i) (i : ι) :
    (B * A * B) i i = 0 := by
  calc
    (B * A * B) i i = ∑ j, ∑ k, B i k * A k j * B i j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hB j i]
    _ = ∑ k, ∑ j, B i k * A k j * B i j := Finset.sum_comm
    _ = 0 := parity_spectrum_form_zero A hA hD (fun j => B i j) Finset.univ

theorem parity_spectrum_pow_symm (A : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (k : ℕ) :
    ∀ i j, (A ^ k) i j = (A ^ k) j i := by
  induction k with
  | zero =>
    intro i j
    simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    intro i j
    calc
      (A ^ (k + 1)) i j = (A ^ k * A) i j := by rw [pow_succ]
      _ = (A * A ^ k) j i := by
        simp only [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro l _
        rw [ih i l, hA l j]
        ring
      _ = (A ^ (k + 1)) j i := by rw [pow_succ']

theorem parity_spectrum_even_diag (A : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (k : ℕ) (i : ι) :
    (A ^ (2 * k)) i i = ∑ j, (A ^ k) i j := by
  rw [show 2 * k = k + k by omega, pow_add]
  exact parity_spectrum_square_diag (A ^ k) (parity_spectrum_pow_symm A hA k) i

theorem parity_spectrum_odd_diag (A : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (k : ℕ) (i : ι) :
    (A ^ (2 * k + 1)) i i = 0 := by
  rw [show 2 * k + 1 = (k + 1) + k by omega, pow_add, pow_succ]
  exact parity_spectrum_sandwich_diag A (A ^ k) hA hD
    (parity_spectrum_pow_symm A hA k) i

theorem parity_spectrum_six_ledger (A : Matrix ι ι (ZMod 2))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (c0 c1 c2 c3 c4 c5 : ZMod 2)
    (hf : A ^ 6 + c5 • A ^ 5 + c4 • A ^ 4 + c3 • A ^ 3 +
      c2 • A ^ 2 + c1 • A + c0 • (1 : Matrix ι ι (ZMod 2)) = 0)
    (i : ι) :
    (∑ j, (A ^ 3) i j) + c4 * (∑ j, (A ^ 2) i j) +
      c2 * (∑ j, A i j) + c0 = 0 := by
  have h := congrArg (fun M : Matrix ι ι (ZMod 2) => M i i) hf
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
  have h6 := parity_spectrum_even_diag A hA 3 i
  have h5 := parity_spectrum_odd_diag A hA hD 2 i
  have h4 := parity_spectrum_even_diag A hA 2 i
  have h3 := parity_spectrum_odd_diag A hA hD 1 i
  have h2 := parity_spectrum_even_diag A hA 1 i
  change (A ^ 6) i i = ∑ j, (A ^ 3) i j at h6
  change (A ^ 5) i i = 0 at h5
  change (A ^ 4) i i = ∑ j, (A ^ 2) i j at h4
  change (A ^ 3) i i = 0 at h3
  change (A ^ 2) i i = ∑ j, (A ^ 1) i j at h2
  have h0 : (1 : Matrix ι ι (ZMod 2)) i i = 1 := by simp
  rw [h6, h5, h4, h3, h2, hD i, h0] at h
  simpa using h

end Erdos552

#print axioms Erdos552.parity_spectrum_form_zero
#print axioms Erdos552.parity_spectrum_square_diag
#print axioms Erdos552.parity_spectrum_sandwich_diag
#print axioms Erdos552.parity_spectrum_pow_symm
#print axioms Erdos552.parity_spectrum_even_diag
#print axioms Erdos552.parity_spectrum_odd_diag
#print axioms Erdos552.parity_spectrum_six_ledger
