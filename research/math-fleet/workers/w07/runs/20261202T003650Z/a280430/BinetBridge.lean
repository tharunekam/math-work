import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

namespace OMA.A280430Audit

open scoped goldenRatio

/-- The summand in Anderson's OEIS formula, with t standing for the string length minus two. -/
noncomputable def binetSummand (t : ℝ) (k : ℕ) : ℝ :=
  (t / (1 + ψ ^ 2) + 2 / (ψ - φ)) * φ ^ k +
  (ψ ^ 2 * t / (1 + ψ ^ 2) - 2 / (ψ - φ)) * ψ ^ k + 2

lemma binetSummand_eq (t : ℝ) (k : ℕ) :
    binetSummand t k = t * (Nat.fib (k+1) : ℝ) - 2 * (Nat.fib k : ℝ) + 2 := by
  let A := t / (1 + ψ ^ 2) + 2 / (ψ - φ)
  let B := ψ ^ 2 * t / (1 + ψ ^ 2) - 2 / (ψ - φ)
  have hden : (1 + ψ ^ 2 : ℝ) ≠ 0 := by positivity
  have hdiff : ψ - φ ≠ 0 := ne_of_lt (sub_neg.mpr (lt_trans Real.goldenConj_neg Real.goldenRatio_pos))
  have sumAB : A+B=t := by
    dsimp [A,B]
    field_simp
    ring
  have cancel : ψ + ψ ^ 2 * φ = 0 := by
    calc ψ + ψ ^ 2 * φ = ψ * (1 + φ * ψ) := by ring
         _ = 0 := by rw [Real.goldenRatio_mul_goldenConj]; ring
  have mixAB : A*ψ+B*φ=2 := by
    calc A*ψ+B*φ = (t / (1+ψ^2))*(ψ+ψ^2*φ) + (2/(ψ-φ))*(ψ-φ) := by
           dsimp [A,B]; ring
         _ = 2 := by rw [cancel, mul_zero, zero_add, div_mul_cancel₀ _ hdiff]
  change A * φ ^ k + B * ψ ^ k + 2 = _
  rw [← Real.fib_succ_sub_goldenConj_mul_fib k, ← Real.fib_succ_sub_goldenRatio_mul_fib k]
  calc _ = (A+B) * (Nat.fib (k+1) : ℝ) - (A*ψ+B*φ) * (Nat.fib k : ℝ) + 2 := by ring
       _ = _ := by rw [sumAB, mixAB]

/-- The source program takes string length j+1 at OEIS index j. -/
noncomputable def sourceSum (j : ℕ) : ℝ :=
  (j : ℝ) + 1 + ∑ k ∈ Finset.range (2*j/3+1), binetSummand (((j : ℝ) + 1) - 2) k

theorem sourceSum_eq_integer (j : ℕ) :
    sourceSum j = ((j : ℤ) + 1 + ∑ k ∈ Finset.range (2*j/3+1),
      (((j : ℤ) - 1) * (Nat.fib (k + 1) : ℤ) - 2 * (Nat.fib k : ℤ) + 2) : ℤ) := by
  simp only [sourceSum, binetSummand_eq]
  push_cast
  simp only [show (j : ℝ) + 1 - 2 = (j : ℝ) - 1 by ring]

end OMA.A280430Audit
