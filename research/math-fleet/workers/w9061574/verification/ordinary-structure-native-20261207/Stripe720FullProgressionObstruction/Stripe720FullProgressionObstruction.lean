import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.GCD.BigOperators

namespace Erdos203Work.FullProgressionObstruction

/-- A missed exponent pair whose coefficient is F supplies infinitely many
prime-producing parameters of any linear CRT class with no fixed divisor. -/
theorem arbitrarily_large_prime_parameters {F a A : ℕ} (hF : F ≠ 0) (hA : A ≠ 0)
    (ha : (1 + F * a).Coprime A) (B : ℕ) :
    ∃ t > B, Nat.Prime (1 + F * (a + A * t)) := by
  have hcF : (1 + F * a).Coprime F :=
    (Nat.add_coprime_iff_left (show F ∣ F * a from ⟨a, rfl⟩)).mpr (Nat.coprime_one_left F)
  have hc : (1 + F * a).Coprime (F * A) := hcF.mul_right ha
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (1 + F * a + (F * A) * B)
      (mul_ne_zero hF hA) hc
  have hle : 1 + F * a ≤ p := by omega
  obtain ⟨t, ht⟩ := hmod.symm.dvd'
  have heq : p = (1 + F * a) + (F * A) * t := by omega
  refine ⟨t, ?_, ?_⟩
  · by_contra! h
    have hh := Nat.mul_le_mul_left (F * A) h
    omega
  · simpa only [heq, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hprime

/-- Pointwise modular nondivisibility at every assigned prime is enough for
the concrete coefficient 2^9*3 = 1536. The modulus includes 6. -/
theorem roster_obstruction (S : Finset ℕ) (a B : ℕ)
    (primes : ∀ p ∈ S, p.Prime)
    (misses : ∀ p ∈ S, ¬ p ∣ 1 + 1536 * a) :
    ∃ t > B, Nat.Prime (1 + 1536 * (a + (6 * S.prod id) * t)) := by
  have hprod : 0 < S.prod id := Finset.prod_pos (fun p hp => (primes p hp).pos)
  have h6 : (1 + 1536 * a).Coprime 6 :=
    (Nat.add_coprime_iff_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 1536) a)).mpr
      (Nat.coprime_one_left 6)
  have hS : (1 + 1536 * a).Coprime (S.prod id) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((primes p hp).coprime_iff_not_dvd.mpr (misses p hp)).symm
  exact arbitrarily_large_prime_parameters (by decide) (by positivity) (h6.mul_right hS) B

end Erdos203Work.FullProgressionObstruction
