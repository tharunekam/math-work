import OMAStatements.S_oeis_a085807

open scoped BigOperators

namespace MathFleet.W853.PairedLaplace

open OMA.S_oeis_a085807

private def border {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (x y : Fin n → ℤ) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = p then (if j = q then c else x j)
             else if j = q then y i else A i j

private theorem border_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p q : Fin n) (x y : Fin n → ℤ) (c : ℤ) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, border A p q x y c i (σ i)) =
      if σ p = q then c * ∏ k ∈ Finset.univ.erase p, A k (σ k)
      else x (σ p) * (y (σ.symm q) *
        ∏ k ∈ (Finset.univ.erase p).erase (σ.symm q), A k (σ k)) := by
  classical
  let h : Fin n → ℤ := fun k => border A p q x y c k (σ k)
  change (∏ k : Fin n, h k) = _
  rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ p)]
  by_cases hp : σ p = q
  · rw [if_pos hp]
    have hx : h p = c := by simp [h, border, hp]
    rw [hx]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hkp := (Finset.mem_erase.mp hk).1
    have hkq : σ k ≠ q := fun eq => hkp (σ.injective (eq.trans hp.symm))
    simp [h, border, hkp, hkq]
  · rw [if_neg hp]
    have hx : h p = x (σ p) := by simp [h, border, hp]
    rw [hx]
    have hkp : σ.symm q ≠ p := by
      intro he
      exact hp ((congrArg σ he).symm.trans (σ.apply_symm_apply q))
    have hk : σ.symm q ∈ Finset.univ.erase p :=
      Finset.mem_erase.mpr ⟨hkp, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase p) h hk]
    have hy : h (σ.symm q) = y (σ.symm q) := by simp [h, border, hkp]
    rw [hy]
    have rest :
        (∏ k ∈ (Finset.univ.erase p).erase (σ.symm q), h k) =
          ∏ k ∈ (Finset.univ.erase p).erase (σ.symm q), A k (σ k) := by
      apply Finset.prod_congr rfl
      intro k hm
      have hkr := (Finset.mem_erase.mp hm).1
      have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hkq : σ k ≠ q := by
        intro he
        exact hkr (σ.injective (he.trans (σ.apply_symm_apply q).symm))
      simp [h, border, hki, hkq]
    rw [rest]

/-- The paired Laplace expansion of two changed boundary rows and columns,
written using the registered integer permanent and its explicit partial matchings. -/
theorem paired_laplace (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (x₁ x₂ y₁ y₂ : Fin n → ℤ) (c₁₁ c₂₂ c₁₂ c₂₁ : ℤ) :
    let B := fun (x y : Fin n → ℤ) (c : ℤ) (i j : Fin n) =>
      if i = p then (if j = q then c else x j)
      else if j = q then y i else A i j
    matrixPerm (B x₁ y₁ c₁₁) + matrixPerm (B x₂ y₂ c₂₂) -
      matrixPerm (B x₁ y₂ c₁₂) - matrixPerm (B x₂ y₁ c₂₁) =
      ∑ σ : Equiv.Perm (Fin n),
        if σ p = q then
          (c₁₁ + c₂₂ - c₁₂ - c₂₁) * ∏ k ∈ Finset.univ.erase p, A k (σ k)
        else (x₁ (σ p) - x₂ (σ p)) * (y₁ (σ.symm q) - y₂ (σ.symm q)) *
          ∏ k ∈ (Finset.univ.erase p).erase (σ.symm q), A k (σ k) := by
  classical
  change matrixPerm (border A p q x₁ y₁ c₁₁) + matrixPerm (border A p q x₂ y₂ c₂₂) -
      matrixPerm (border A p q x₁ y₂ c₁₂) - matrixPerm (border A p q x₂ y₁ c₂₁) = _
  simp only [matrixPerm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ p = q
  · simp only [border_product, if_pos h]
    ring
  · simp only [border_product, if_neg h]
    ring

end MathFleet.W853.PairedLaplace
