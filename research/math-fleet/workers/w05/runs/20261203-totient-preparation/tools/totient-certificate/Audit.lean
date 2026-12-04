import Mathlib

namespace TotientCertificate

theorem «unit» : Nat.totient 1 = 1 := by
  exact Nat.totient_one

theorem «prime_two» : Nat.totient 2 = 1 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 2 := by norm_num
  have hf1 : Nat.totient 2 = 1 := by
    simpa using Nat.totient_prime_pow_succ hp1 0
  have h1 : Nat.totient 2 = 1 := by
    calc
      Nat.totient 2 = Nat.totient (2 * 1) := by norm_num
      _ = Nat.totient 2 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 1 := by rw [hf1, h0]
  exact h1

theorem «prime_power» : Nat.totient 6561 = 4374 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 3 := by norm_num
  have hf1 : Nat.totient 6561 = 4374 := by
    simpa using Nat.totient_prime_pow_succ hp1 7
  have h1 : Nat.totient 6561 = 4374 := by
    calc
      Nat.totient 6561 = Nat.totient (6561 * 1) := by norm_num
      _ = Nat.totient 6561 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 4374 := by rw [hf1, h0]
  exact h1

theorem «large_composite» : Nat.totient 252047376000000 = 57610828800000 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 7 := by norm_num
  have hf1 : Nat.totient 2401 = 2058 := by
    simpa using Nat.totient_prime_pow_succ hp1 3
  have h1 : Nat.totient 2401 = 2058 := by
    calc
      Nat.totient 2401 = Nat.totient (2401 * 1) := by norm_num
      _ = Nat.totient 2401 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 2058 := by rw [hf1, h0]
  have hp2 : Nat.Prime 5 := by norm_num
  have hf2 : Nat.totient 15625 = 12500 := by
    simpa using Nat.totient_prime_pow_succ hp2 5
  have h2 : Nat.totient 37515625 = 25725000 := by
    calc
      Nat.totient 37515625 = Nat.totient (15625 * 2401) := by norm_num
      _ = Nat.totient 15625 * Nat.totient 2401 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 25725000 := by rw [hf2, h1]
  have hp3 : Nat.Prime 3 := by norm_num
  have hf3 : Nat.totient 6561 = 4374 := by
    simpa using Nat.totient_prime_pow_succ hp3 7
  have h3 : Nat.totient 246140015625 = 112521150000 := by
    calc
      Nat.totient 246140015625 = Nat.totient (6561 * 37515625) := by norm_num
      _ = Nat.totient 6561 * Nat.totient 37515625 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 112521150000 := by rw [hf3, h2]
  have hp4 : Nat.Prime 2 := by norm_num
  have hf4 : Nat.totient 1024 = 512 := by
    simpa using Nat.totient_prime_pow_succ hp4 9
  have h4 : Nat.totient 252047376000000 = 57610828800000 := by
    calc
      Nat.totient 252047376000000 = Nat.totient (1024 * 246140015625) := by norm_num
      _ = Nat.totient 1024 * Nat.totient 246140015625 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 57610828800000 := by rw [hf4, h3]
  exact h4

theorem «large_prime_factor» : Nat.totient 16000048 = 8000016 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 1000003 := by norm_num
  have hf1 : Nat.totient 1000003 = 1000002 := by
    simpa using Nat.totient_prime_pow_succ hp1 0
  have h1 : Nat.totient 1000003 = 1000002 := by
    calc
      Nat.totient 1000003 = Nat.totient (1000003 * 1) := by norm_num
      _ = Nat.totient 1000003 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 1000002 := by rw [hf1, h0]
  have hp2 : Nat.Prime 2 := by norm_num
  have hf2 : Nat.totient 16 = 8 := by
    simpa using Nat.totient_prime_pow_succ hp2 3
  have h2 : Nat.totient 16000048 = 8000016 := by
    calc
      Nat.totient 16000048 = Nat.totient (16 * 1000003) := by norm_num
      _ = Nat.totient 16 * Nat.totient 1000003 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 8000016 := by rw [hf2, h1]
  exact h2

end TotientCertificate

#print axioms TotientCertificate.unit
#print axioms TotientCertificate.prime_two
#print axioms TotientCertificate.prime_power
#print axioms TotientCertificate.large_composite
#print axioms TotientCertificate.large_prime_factor
