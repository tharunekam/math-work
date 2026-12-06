import OMAStatements.S_oeis_a085807

open scoped BigOperators

namespace MathFleet.W853.PairedLaplaceExpected

open OMA.S_oeis_a085807

def expected : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (x₁ x₂ y₁ y₂ : Fin n → ℤ) (c₁₁ c₂₂ c₁₂ c₂₁ : ℤ),
    let B := fun (x y : Fin n → ℤ) (c : ℤ) (i j : Fin n) =>
      if i = p then (if j = q then c else x j)
      else if j = q then y i else A i j
    matrixPerm (B x₁ y₁ c₁₁) + matrixPerm (B x₂ y₂ c₂₂) -
      matrixPerm (B x₁ y₂ c₁₂) - matrixPerm (B x₂ y₁ c₂₁) =
      ∑ σ : Equiv.Perm (Fin n),
        if σ p = q then
          (c₁₁ + c₂₂ - c₁₂ - c₂₁) * ∏ k ∈ Finset.univ.erase p, A k (σ k)
        else (x₁ (σ p) - x₂ (σ p)) * (y₁ (σ.symm q) - y₂ (σ.symm q)) *
          ∏ k ∈ (Finset.univ.erase p).erase (σ.symm q), A k (σ k)

end MathFleet.W853.PairedLaplaceExpected

/-- Independent checker target. -/
def W853Expected : Prop := MathFleet.W853.PairedLaplaceExpected.expected
