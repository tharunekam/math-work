import Mathlib

open scoped BigOperators

namespace Erdos552

/-- The residual commutator, proved for actual finite real matrices. -/
theorem srg_matrix_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (ell : ι → ℝ) (lam mu : ℝ)
    (hs : ∀ i j, L i j = L j i)
    (hrow : ∀ i, ∑ z, L i z = ell i)
    (i j : ι) :
    let J : Matrix ι ι ℝ := fun _ _ => 1
    let D := Matrix.diagonal (fun v => mu-ell v)
    let R := L*L - (lam-mu) • L - mu • J + D
    (L*R-R*L) i j = (ell i-ell j)*(L i j-mu) := by
  dsimp only
  let J : Matrix ι ι ℝ := fun _ _ => 1
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun v => mu-ell v)
  change (L*(L*L-(lam-mu) • L-mu • J+D) -
    (L*L-(lam-mu) • L-mu • J+D)*L) i j = _
  have hJL : (L*J) i j = ell i := by
    rw [Matrix.mul_apply]
    simpa [J] using hrow i
  have hJR : (J*L) i j = ell j := by
    rw [Matrix.mul_apply]
    simp only [J, one_mul]
    calc
      (∑ z, L z j) = ∑ z, L j z := Finset.sum_congr rfl (fun z _ => hs z j)
      _ = ell j := hrow j
  have hDL : (L*D) i j = L i j*(mu-ell j) := by
    simp [Matrix.mul_apply, D, Matrix.diagonal, mul_ite]
  have hDR : (D*L) i j = (mu-ell i)*L i j := by
    simp [Matrix.mul_apply, D, Matrix.diagonal, ite_mul]
  have hmulL (B : Matrix ι ι ℝ) (r : ℝ) :
      L*(r • B) = r • (L*B) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hmulR (B : Matrix ι ι ℝ) (r : ℝ) :
      (r • B)*L = r • (B*L) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hcube : L*(L*L) = (L*L)*L := (mul_assoc L L L).symm
  simp only [mul_add, mul_sub, add_mul, sub_mul, hmulL, hmulR, hcube,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hJL, hJR, hDL, hDR]
  ring

/-- Finite weighted cost ledger from the pointwise adjacent-pair inequality. -/
theorem srg_matrix_zero_cost {ι : Type*} [Fintype ι]
    (L C : ι → ι → ℝ) (ell : ι → ℝ) (lam : ℝ)
    (hn : ∀ i j, 0 ≤ L i j)
    (hrow : ∀ i, ∑ j, L i j = ell i)
    (hc : ∀ i j, L i j ≠ 0 → C i j ≤ ell i-1) :
    (∑ i : ι, ell i * |ell i-1-lam|) ≤
      ∑ i : ι, ∑ j : ι, (L i j*(ell i-1-C i j) + L i j*|C i j-lam|) := by
  apply Finset.sum_le_sum
  intro i _
  calc
    ell i * |ell i-1-lam| = (∑ j : ι, L i j) * |ell i-1-lam| := by rw [hrow]
    _ = ∑ j : ι, L i j * |ell i-1-lam| := by rw [Finset.sum_mul]
    _ ≤ ∑ j : ι, (L i j*(ell i-1-C i j) + L i j*|C i j-lam|) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hz : L i j = 0
      · simp [hz]
      have he : ell i-1-lam = (ell i-1-C i j)+(C i j-lam) := by ring
      have ht : |ell i-1-lam| ≤ ell i-1-C i j+|C i j-lam| := by
        rw [he]
        calc
          |ell i-1-C i j+(C i j-lam)| ≤ |ell i-1-C i j|+|C i j-lam| := abs_add_le _ _
          _ = ell i-1-C i j+|C i j-lam| := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hc i j hz))]
      calc
        L i j * |ell i-1-lam| ≤ L i j*(ell i-1-C i j+|C i j-lam|) :=
          mul_le_mul_of_nonneg_left ht (hn i j)
        _ = _ := by ring

end Erdos552

#print axioms Erdos552.srg_matrix_commutator
#print axioms Erdos552.srg_matrix_zero_cost
