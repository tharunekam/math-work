import Mathlib.NumberTheory.Fermat
import ResidualFermatNumerics

/-! A second fixed prime divisor beyond the marked residual witness.
The prime-power argument generalizes the first W9061598 two-cofactor
argument to any Fermat base coprime to the tested prime. -/

namespace E1052ResidualFermat

private theorem dvd_sub_one_of_mod_one {x d : Nat} (h : x % d = 1) : d ∣ x - 1 := by
  refine ⟨x / d, ?_⟩
  have eq := Nat.div_add_mod x d
  rw [h] at eq
  omega

private theorem prime_minus_one_dvd_power_minus_one {p : Nat} (hp : 2 < p) (k : Nat) :
    p - 1 ∣ p ^ k - 1 := by
  have hsmall : 1 < p - 1 := by omega
  have he : p = 1 + (p - 1) := by omega
  have hmod : p % (p - 1) = 1 := by
    calc p % (p - 1) = (1 + (p - 1)) % (p - 1) := congrArg (· % (p - 1)) he
         _ = 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
  apply dvd_sub_one_of_mod_one
  rw [Nat.pow_mod, hmod, Nat.one_pow, Nat.mod_eq_of_lt hsmall]

/-- If all prime divisors of a positive integer equal p, it is a power of p. -/
private theorem power_of_unique_prime {p a : Nat} (hp : Nat.Prime p) (ha : 0 < a)
    (only : ∀ q : Nat, Nat.Prime q → q ∣ a → q = p) : ∃ k : Nat, a = p ^ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · exact ⟨0, h1⟩
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
    have hqp := only q hq hqa
    subst q
    obtain ⟨b, hab⟩ := hqa
    have hb : 0 < b := by
      by_cases h : b = 0
      · simp [hab, h] at ha
      · omega
    have lt : b < a := by
      rw [hab]
      calc b = 1 * b := (Nat.one_mul b).symm
           _ < p * b := Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hba : b ∣ a := ⟨p, hab.trans (Nat.mul_comm _ _)⟩
    obtain ⟨k, hk⟩ := ih b lt hb (fun r hpr hrb => only r hpr (Nat.dvd_trans hrb hba))
    exact ⟨k+1, by rw [hab, hk, Nat.pow_succ, Nat.mul_comm]⟩

/-- No prime divisor of the residual satisfies the individual Korselt divisibility. -/
theorem predecessor_not_dvd {p : ℕ} (hp : p.Prime) (hd : p ∣ residual) :
    ¬ p - 1 ∣ residual - 1 := by
  intro hdiv
  have hp3 : p ≠ 3 := fun eq => numerical_data.2.2.1 (eq ▸ hd)
  have cop : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr hp3.symm
  have hfl := Nat.ModEq.pow_card_sub_one_eq_one hp cop
  have fermat : 3 ^ (p - 1) % p = 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hfl
  obtain ⟨t, ht⟩ := hdiv
  have rem : (3 ^ (residual - 1) % residual) % p = 1 := by
    rw [Nat.mod_mod_of_dvd _ hd, ht, Nat.pow_mul, Nat.pow_mod, fermat,
      Nat.one_pow, Nat.mod_eq_of_lt hp.one_lt]
  have common := Nat.dvd_gcd hd (dvd_sub_one_of_mod_one rem)
  rw [base_three_gcd] at common
  exact hp.not_dvd_one common

/-- There is another prime divisor of the fixed residual besides any specified one. -/
theorem another_fixed_prime {r : ℕ} (hr : r.Prime) (hd : r ∣ residual) :
    ∃ s : ℕ, s.Prime ∧ s ∣ residual ∧ s ≠ r := by
  classical
  by_contra h
  have only (s : ℕ) (hs : s.Prime) (hds : s ∣ residual) : s = r := by
    by_contra hne
    exact h ⟨s, hs, hds, hne⟩
  obtain ⟨size, odd, _, _⟩ := numerical_data
  obtain ⟨k, eq⟩ := power_of_unique_prime hr (by omega) only
  have hr2 : r ≠ 2 := fun h => odd (h ▸ hd)
  apply predecessor_not_dvd hr hd
  exact eq ▸ prime_minus_one_dvd_power_minus_one (lt_of_le_of_ne hr.two_le hr2.symm) k

private theorem prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    by_cases hres : p % 3 = 2
    · exact ⟨p, hp, hpn, hres⟩
    obtain ⟨m, hm⟩ := hpn
    have hpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      simp [hm, hm0] at hn
    have hsmall : m < n := by
      rw [hm]
      calc m = 1 * m := (Nat.one_mul m).symm
           _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
    have hprod : ((p % 3) * (m % 3)) % 3 = 2 := by
      rw [← Nat.mul_mod, ← hm]
      exact hn
    have hne : p % 3 ≠ 0 := by
      intro h
      simp [h] at hprod
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    have hres1 : p % 3 = 1 := by omega
    have hmres : m % 3 = 2 := by simpa [hres1] using hprod
    obtain ⟨r, hr, hrd, hrr⟩ := ih m hsmall hmres
    exact ⟨r, hr, hrd.trans ⟨p, hm.trans (Nat.mul_comm _ _)⟩, hrr⟩

/-- Two distinct fixed residual factors, including a prime that is two modulo three. -/
theorem fixed_pair : ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ∣ residual ∧
    s ∣ residual ∧ r ≠ s ∧ r % 3 = 2 := by
  obtain ⟨r, hr, hrd, hrr⟩ := prime_two_mod_three numerical_data.2.2.2
  obtain ⟨s, hs, hsd, hsr⟩ := another_fixed_prime hr hrd
  exact ⟨r, s, hr, hs, hrd, hsd, hsr.symm, hrr⟩

end E1052ResidualFermat
