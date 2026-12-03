import standalone.CorrectedA379773

/-! An independently spelled-out source-type check for the corrected cutoff. The
only arithmetic predicates in the specification are Mathlib definitions. -/
namespace A379773.SourceAudit

private def radical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

private def eligible (k : ℕ) : Prop :=
  ¬ IsPrimePow k ∧ ∃ m : ℕ, 1 < m ∧ m ^ 3 ∣ k

private def pairCount (k : ℕ) : ℕ :=
  (k.divisors.filter (fun d =>
      d < k / d ∧ Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧
      Nat.gcd d (k / d) ≠ k / d ∧
      ((radical d ∣ k / d ∧ ¬ radical (k / d) ∣ d) ∨
       (radical (k / d) ∣ d ∧ ¬ radical d ∣ k / d)))).card

private def strictRecord (k : ℕ) : Prop :=
  eligible k ∧ ∀ j : ℕ, j < k → eligible j → pairCount j < pairCount k

private def powerfulNonPrimePower (k : ℕ) : Prop :=
  1 < k ∧ ¬ IsPrimePow k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

example : ∀ k : ℕ, 293388480000 < k → strictRecord k → powerfulNonPrimePower k :=
  A379773.corrected_tail

example : ∀ n : ℕ, 70 ≤ n → powerfulNonPrimePower (Nat.nth strictRecord (n - 1)) :=
  A379773.corrected_indexed_tail

example : strictRecord 293388480000 := A379773.sharp_boundary_record

example : ¬ powerfulNonPrimePower 293388480000 := A379773.sharp_boundary_not_powerful

#print axioms A379773.sharp_boundary_record
#print axioms A379773.sharp_boundary_not_powerful
#print axioms A379773.corrected_tail
#print axioms A379773.corrected_indexed_tail
end A379773.SourceAudit
