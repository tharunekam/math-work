module
prelude

public import A239207RegisteredFormula
public import PartitionTailProgressionCore

public section
namespace PartitionTailProgression

open OMA.S_oeis_a239207

noncomputable def catalogModulus (n : Nat) : Nat := pt n * q n * r n

private theorem three_factor_window (n x y z : Nat) :
    (∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * x * y * z - 1).Prime) ↔
      ∃ p : Nat, p.Prime ∧ p < n * (x * y * z) ∧ x * y * z ∣ p + 1 := by
  have hz : ¬ Nat.Prime 0 := fun h => Nat.not_succ_le_zero 1 (Nat.prime_def.mp h).1
  simpa only [Nat.mul_assoc] using bounded_iff Nat.Prime hz n (x * y * z)

theorem catalog_window_iff (n : Nat) :
    (∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * pt n * q n * r n - 1).Prime) ↔
      ∃ p : Nat, p.Prime ∧ p < n * catalogModulus n ∧ catalogModulus n ∣ p + 1 :=
  three_factor_window n (pt n) (q n) (r n)

theorem registered_H2_iff_short_prime :
    OMA.R_oeis_a239207_R1.H2 ↔
      ∀ n : Nat, 1016 < n →
        ∃ p : Nat, p.Prime ∧ p < n * catalogModulus n ∧ catalogModulus n ∣ p + 1 := by
  rw [A239207Tail.Join.original_H2_formula_iff_after_1016]
  constructor
  · intro h n hn
    exact (catalog_window_iff n).mp (h n hn)
  · intro h n hn
    exact (catalog_window_iff n).mpr (h n hn)

#print axioms catalog_window_iff
#print axioms registered_H2_iff_short_prime
end PartitionTailProgression
