import SectorSeedArithmetic
import UnitaryCommonSuccessors
import OutsidePrimePrimary

/-! Select an active component's prime in the actual repeated-53 unitary setting. -/
namespace SectorSeed

/-- Each nonidentity sector has a nonidentity seed that is an ordinary prime of
the unitary perfect number. The multiplier may be any natural number here. -/
theorem exists_unitary_seed {n k t C : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : OutsidePrimeBalance.Unique53 n) (binary : padicValNat 2 n % 4 = 2)
    (hk : 2 ≤ k) (level : n.factorization 53 = 2 ^ k * t)
    (gt : 1 < C) (active : C % 11 ≠ 1) (sector : C ∣ (((53 ^ (2 ^ k)) ^ t + 1) / 2)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ C ∧ p ∣ n ∧ p % 11 ≠ 1 ∧ 5 < p ∧ p ≠ 53 := by
  have balance : OutsidePrimeBalance.Balance n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have aMod : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have facts := OutsidePrimePrimary.facts unit.2.ne' balance unique aMod hk level
  obtain ⟨p, prime, divides, inN, nonone, large, ne53⟩ :=
    SectorSeedArithmetic.select gt active sector facts.dvd_n facts.odd_mod
      facts.not_three facts.not_five facts.not_fiftythree
  exact ⟨p, UnitaryCommonSuccessors.elementary_iff_prime.mp prime, divides,
    inN, nonone, large, ne53⟩

end SectorSeed
