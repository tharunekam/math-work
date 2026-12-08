import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

namespace OddComponentBudget

/-- An odd component supplies a factor of two, and a component indexed by
a residue-three integer supplies a second factor of two. -/
theorem weighted_count (S : Finset ℕ) (odd : ∀ q ∈ S, Odd q) :
    S.card + (S.filter (fun q => q % 4 = 3)).card ≤ ∑ q ∈ S, (1+q).factorization 2 := by
  classical
  calc
    S.card + (S.filter (fun q => q % 4 = 3)).card =
        ∑ q ∈ S, (1 + if q % 4 = 3 then 1 else 0 : ℕ) := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have nz : 1+q ≠ 0 := by omega
      by_cases residue : q % 4 = 3
      · simp only [if_pos residue]
        apply (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
        change 4 ∣ 1+q
        omega
      · simp only [if_neg residue, add_zero]
        apply (Nat.prime_two.dvd_iff_one_le_factorization nz).mp
        obtain ⟨k,hk⟩ := odd q hq
        omega

#print axioms weighted_count
end OddComponentBudget
