import UnitaryEndpointExclusions
import NextSeedBounds

/-! Lower bounds for a prime in the two return congruences dividing the actual 53-component. -/
namespace UnitaryNextSeedBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf single_dvd)

private theorem odd_mod {t : ℕ} (ht : Odd t) : t % 2 = 1 := by
  obtain ⟨j, hj⟩ := ht
  omega

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique

private theorem component {e : ℕ} (he : n.factorization 53 = e) : 53^e+1 ∣ 2*n := by
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have form := single_dvd h (mem_pf h.2.ne' (by norm_num : Nat.Prime 53) n53)
  simpa only [he, Nat.add_comm 1] using form

theorem lower18 {t q : ℕ} (he : n.factorization 53 = 2^18*t) (ht : Odd t)
    (prime : q.Prime) (cls : q % (3*2^(18+2)) = 1) (ret : 53^2 ∣ q+1)
    (seed : q ∣ 53^(2^18*t)+1) : 308017102849 ≤ q := by
  refine NextSeedBounds.lower18 (q := q) (t := t)
    (Nat.prime_def.mp prime) cls ret ?_ (odd_mod ht) seed
  intro eq
  subst q
  exact UnitaryEndpointExclusions.endpoint18_absent h unique
    ((by decide : Nat.Coprime 210817253377 2).dvd_of_dvd_mul_left
      (seed.trans (component h unique (e := 2^18*t) he)))

theorem lower24 {t q : ℕ} (he : n.factorization 53 = 2^24*t) (ht : Odd t)
    (prime : q.Prime) (cls : q % (3*2^(24+2)) = 1) (ret : 53^2 ∣ q+1)
    (seed : q ∣ 53^(2^24*t)+1) : 49261395836929 ≤ q := by
  refine NextSeedBounds.lower24 (q := q) (t := t)
    (Nat.prime_def.mp prime) cls ret ?_ (odd_mod ht) seed
  intro eq
  subst q
  exact UnitaryEndpointExclusions.endpoint24_absent h unique
    ((by decide : Nat.Coprime 3453757685761 2).dvd_of_dvd_mul_left
      (seed.trans (component h unique (e := 2^24*t) he)))

end UnitaryNextSeedBounds
