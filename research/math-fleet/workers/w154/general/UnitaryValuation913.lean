import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1

/-! Excluding 11 and 83 from the 2-adic valuation of a unitary perfect number.
OjusSinghal's canonical `odd_sieve_extra` covers all eight registered specializations.
The 83 proof below uses only large-prime residues modulo 3, without the other regional hypotheses.
The witness 46202197673 already appears in @7fff-zip’s `not_dvd_m_83` and in
@honggyu420’s reduction. Here the argument avoids certifying primality of that witness.
The chain 397 → 199 previously appeared in @adammcarter's `e2_class_22` for a
repeated prime 5 of exponent 2. Here only the simplicity of 397 and exclusion
of 199 are needed for this chain. -/

namespace UnitaryValuation913

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd seed_dvd single_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1
  (two_pow_add_one_dvd)

variable {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2)

include hn ha

/-- Modulo-3 control of the prime divisors above 53 suffices for the 83 exclusion. -/
theorem not_dvd_83 (hlarge : ∀ p ∈ n.primeFactors, 53 < p → p % 3 = 1) :
    ¬ 83 ∣ padicValNat 2 n := by
  intro h83
  have hseed := seed_dvd ha (by decide : 83 % 2 = 1) h83
  rw [Nat.add_comm 1] at hseed
  have hd : 46202197673 ∣ 2 ^ (2 * 83) + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have hdiv := (hd.trans hseed).trans (two_pow_add_one_dvd hn (by omega))
  obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 46202197673 (by decide +kernel)
  have hcop : Nat.gcd 46202197673 (Nat.factorial 53) = 1 := by decide +kernel
  have hbig : 53 < q := by
    by_contra! hle
    have h := Nat.dvd_gcd hqd (Nat.dvd_factorial hq.pos hle)
    rw [hcop] at h
    exact hq.not_dvd_one h
  have hq1 := hlarge q (mem_pf hn.2.ne' hq (hqd.trans hdiv)) hbig
  omega

/-- If 397 is simple whenever present and 199 is absent, then 11 is excluded. -/
theorem not_dvd_11 (hsimple : 397 ∈ n.primeFactors → n.factorization 397 = 1)
    (h199 : ¬ 199 ∣ n) : ¬ 11 ∣ padicValNat 2 n := by
  intro h11
  have hseed := seed_dvd ha (by decide : 11 % 2 = 1) h11
  rw [Nat.add_comm 1] at hseed
  have hd : 397 ∣ 2 ^ (2 * 11) + 1 := by decide +kernel
  have hp := mem_pf hn.2.ne' (by decide +kernel : Nat.Prime 397)
    ((hd.trans hseed).trans (two_pow_add_one_dvd hn (by omega)))
  have hv := hsimple hp
  have h398 : 398 ∣ 2 * n := by simpa only [hv, pow_one] using single_dvd hn hp
  exact h199 (odd_dvd (by decide : Nat.Coprime 199 2) ((by decide : 199 ∣ 398).trans h398))

variable
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4)

include hrep hres

/-- The common structural conditions of the registered cases imply both exclusions. -/
theorem not_dvd_11_and_83 : (¬ 11 ∣ padicValNat 2 n) ∧ (¬ 83 ∣ padicValNat 2 n) := by
  have h199 : ¬ 199 ∣ n := by
    intro hd
    have hp := mem_pf hn.2.ne' (by decide +kernel : Nat.Prime 199) hd
    exact (hres 199 hp (by decide) (by decide) (by decide) (by decide)).2 (by decide)
  exact ⟨not_dvd_11 hn ha (fun hp => fac_one hn.2.ne' hrep hp (by decide) (by decide)) h199,
    not_dvd_83 hn ha (fun p hp hbig => (hres p hp (by omega) (by omega) (by omega) (by omega)).1)⟩

/-- Under the common structural conditions, the 2-adic valuation is coprime to 913. -/
theorem coprime_913 : Nat.Coprime (padicValNat 2 n) 913 := by
  obtain ⟨h11, h83⟩ := not_dvd_11_and_83 hn ha hrep hres
  change Nat.Coprime (padicValNat 2 n) (11 * 83)
  rw [Nat.coprime_mul_iff_right]
  exact ⟨((by decide +kernel : Nat.Prime 11).coprime_iff_not_dvd.mpr h11).symm,
    ((by decide +kernel : Nat.Prime 83).coprime_iff_not_dvd.mpr h83).symm⟩

end UnitaryValuation913
