import TenFactorPrimeCovers
import Mathlib.Data.Nat.PrimeFin

namespace A154258.TenFactorProgressionResidues

open TenFactorSampleValues TenFactorPrimeCovers

/-- Nine odd prime divisors leave an actual duplicated shift in a unit residual class. -/
theorem exists_unit_sample (modulus inputResidue : Nat)
    (odd_modulus : Odd modulus) (few_factors : modulus.primeFactors.card ≤ 9) :
    ∃ index ∈ Finset.range 255, ∃ residual : Nat,
      residual.Coprime modulus ∧
      (residual + values index) % modulus = inputResidue % modulus := by
  classical
  have positive : 0 < modulus := by
    obtain ⟨k, equation⟩ := odd_modulus
    omega
  have odd_remainder : modulus % 2 = 1 := by
    obtain ⟨k, equation⟩ := odd_modulus
    omega
  have prime_conditions :
      ∀ prime ∈ modulus.primeFactors, prime.Prime ∧ 2 < prime := by
    intro prime member
    have is_prime := Nat.prime_of_mem_primeFactors member
    have divides := Nat.dvd_of_mem_primeFactors member
    refine ⟨is_prime, ?_⟩
    have lower := is_prime.two_le
    by_contra too_small
    have equal : prime = 2 := by omega
    subst prime
    have even_remainder := Nat.mod_eq_zero_of_dvd divides
    omega
  have uncovered : ∃ index ∈ Finset.range 255,
      ∀ prime ∈ modulus.primeFactors,
        values index % prime ≠ inputResidue % prime := by
    by_contra! covered
    have cover : Finset.range 255 ⊆ modulus.primeFactors.biUnion
        (fun prime => residueClass prime (inputResidue % prime)) := by
      intro index member
      obtain ⟨prime, in_factors, same⟩ := covered index member
      exact Finset.mem_biUnion.mpr
        ⟨prime, in_factors, Finset.mem_filter.mpr ⟨member, same⟩⟩
    have needed := ten_primes_required modulus.primeFactors
      (fun prime => inputResidue % prime) prime_conditions cover
    omega
  obtain ⟨index, member, avoids⟩ := uncovered
  let residual := modulus * (values index + 1) + inputResidue - values index
  have enough : values index ≤ modulus * (values index + 1) + inputResidue := by
    have multiplication : values index + 1 ≤ modulus * (values index + 1) := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (values index + 1) (show 1 ≤ modulus by omega)
    omega
  have equation : residual + values index = modulus * (values index + 1) + inputResidue :=
    Nat.sub_add_cancel enough
  have coprime : residual.Coprime modulus := by
    change Nat.gcd residual modulus = 1
    by_contra different
    let prime := (Nat.gcd residual modulus).minFac
    have is_prime : prime.Prime := Nat.minFac_prime different
    have in_gcd : prime ∣ Nat.gcd residual modulus := Nat.minFac_dvd _
    have divides_modulus : prime ∣ modulus :=
      in_gcd.trans (Nat.gcd_dvd_right residual modulus)
    have divides_residual : prime ∣ residual :=
      in_gcd.trans (Nat.gcd_dvd_left residual modulus)
    have same : values index % prime = inputResidue % prime := by
      have reduced := congrArg (fun value => value % prime) equation
      simpa only [Nat.add_mod, Nat.mul_mod,
        Nat.mod_eq_zero_of_dvd divides_modulus,
        Nat.mod_eq_zero_of_dvd divides_residual,
        Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] using reduced
    exact avoids prime
      (is_prime.mem_primeFactors divides_modulus (Nat.ne_of_gt positive)) same
  refine ⟨index, member, residual, coprime, ?_⟩
  rw [equation]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
    Nat.zero_add, Nat.mod_mod]

#print axioms exists_unit_sample

end A154258.TenFactorProgressionResidues
