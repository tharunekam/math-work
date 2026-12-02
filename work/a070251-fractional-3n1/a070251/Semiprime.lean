import PrimeSupport
import Mathlib.RingTheory.Radical.NatInt

namespace A070251

open UniqueFactorizationMonoid

/-- The larger prime cannot occur in the product attached to twice that prime. -/
theorem prime_not_dvd_twice_prime {p : ℕ} (hp : Nat.Prime p) : ¬ p ∣ a (2 * p) := by
  intro hpa
  change p ∣ (S (2 * p)).prod (fun k => k) at hpa
  obtain ⟨k, hk, hpk⟩ := hp.prime.exists_mem_finset_dvd hpa
  obtain ⟨⟨hkpos, hkn⟩, _, hknot⟩ := mem_S.mp hk
  obtain ⟨m, hkm⟩ := hpk
  rw [hkm] at hkpos hkn hknot
  have hmle : m ≤ 2 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using hkn) hp.pos
  have hmpos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hkpos
  interval_cases m <;> simp_all [Nat.mul_comm]

/-- Six supplies the prime 3, which is absent from twice a prime greater than 3. -/
theorem six_factor_twice_prime {p : ℕ} (hp : Nat.Prime p) (h3p : 3 < p) :
    6 ∈ S (2 * p) ∧ ¬ 3 ∣ 2 * p := by
  have hprime3 : Nat.Prime 3 := by decide
  have hnot3 : ¬ 3 ∣ 2 * p := by
    intro h
    rcases hprime3.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 3 ∣ 2) h
    · have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq hprime3 hp).mp h
      omega
  refine ⟨mem_S.mpr ⟨⟨by decide, by omega⟩, ?_, ?_⟩, hnot3⟩
  · have h2g : 2 ∣ Nat.gcd 6 (2 * p) :=
      Nat.dvd_gcd (by decide) (dvd_mul_right 2 p)
    have hle : 2 ≤ Nat.gcd 6 (2 * p) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (2 * p) (by decide)) h2g
    omega
  · exact fun h => hnot3 ((by decide : 3 ∣ 6).trans h)

/-- All of the entry's explicit radical and gcd conjectures for n = 2p, p > 3. -/
theorem twice_prime_conjectures {p : ℕ} (hp : Nat.Prime p) (h3p : 3 < p) :
    1 < Nat.gcd (2 * p) (a (2 * p)) ∧
      ¬ radical (2 * p) ∣ a (2 * p) ∧
      ¬ radical (a (2 * p)) ∣ 2 * p ∧
      ¬ p ∣ a (2 * p) := by
  obtain ⟨h6, hnot3⟩ := six_factor_twice_prime hp h3p
  have h6a : 6 ∣ a (2 * p) := factor_dvd h6
  have h2a : 2 ∣ a (2 * p) := (by decide : 2 ∣ 6).trans h6a
  have h3a : 3 ∣ a (2 * p) := (by decide : 3 ∣ 6).trans h6a
  have hpn : p ∣ 2 * p := dvd_mul_left p 2
  have hpr : p ∣ radical (2 * p) :=
    (dvd_radical_iff_of_irreducible hp.prime.irreducible (by omega)).mpr hpn
  have h3r : 3 ∣ radical (a (2 * p)) :=
    (dvd_radical_iff_of_irreducible (by decide : Nat.Prime 3).prime.irreducible
      (Nat.ne_of_gt (a_pos (2 * p)))).mpr h3a
  refine ⟨?_, ?_, ?_, prime_not_dvd_twice_prime hp⟩
  · have h2g : 2 ∣ Nat.gcd (2 * p) (a (2 * p)) :=
      Nat.dvd_gcd (dvd_mul_right 2 p) h2a
    have hle : 2 ≤ Nat.gcd (2 * p) (a (2 * p)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (2 * p) (a_pos (2 * p))) h2g
    omega
  · exact fun h => prime_not_dvd_twice_prime hp (hpr.trans h)
  · exact fun h => hnot3 (h3r.trans h)

end A070251
