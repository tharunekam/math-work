import UnitaryCommonSuccessors

/-! Divisibility hypotheses for the prime-half obstruction under unitary perfection. -/
namespace CanonicalHalves

open OutsidePrimeBalance

theorem eleven_not_dvd {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (binary : padicValNat 2 n % 4 = 2) : ¬ 11 ∣ n := by
  have balance : Balance n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit
  have aMod : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have m5 := (small_primes unit.2.ne' balance unique aMod).2
  intro eleven
  have m11 : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, eleven, unit.2.ne'⟩
  have pair := pair_dvd balance m5 m11 (by decide)
  rw [ordinary_eq unit.2.ne' unique m5 (by decide) (by decide),
      ordinary_eq unit.2.ne' unique m11 (by decide) (by decide)] at pair
  have copies : (3 : ℕ)^2 ∣ 2*n :=
    (by decide : (3 : ℕ)^2 ∣ (5+1)*(11+1)).trans pair
  have nine : (3 : ℕ)^2 ∣ n :=
    (by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left copies
  exact (by decide : (3 : ℕ) ≠ 53) ((unique 3).mp ⟨by decide, by decide, nine⟩)

theorem half_dvd {n p : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (unique : Unique53 n) (prime : p.Prime) (p2 : p ≠ 2) (p53 : p ≠ 53)
    (hp : p ∣ n) : (p+1)/2 ∣ n := by
  have component := UnitaryCommonSuccessors.ordinary_components unit unique p
    (UnitaryCommonSuccessors.elementary_iff_prime.mpr prime) p2 p53 hp
  obtain ⟨a, ha⟩ := prime.odd_of_ne_two p2
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rwa [show 2*((p+1)/2) = p+1 by omega]

end CanonicalHalves
