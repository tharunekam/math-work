import Mathlib

namespace TotientCertificate

theorem false_prime_input : Nat.totient 9 = 8 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 9 := by norm_num
  have hf1 : Nat.totient 9 = 8 := by
    simpa using Nat.totient_prime_pow_succ hp1 0
  have h1 : Nat.totient 9 = 8 := by
    calc
      Nat.totient 9 = Nat.totient (9 * 1) := by norm_num
      _ = Nat.totient 9 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 8 := by rw [hf1, h0]
  exact h1

end TotientCertificate
