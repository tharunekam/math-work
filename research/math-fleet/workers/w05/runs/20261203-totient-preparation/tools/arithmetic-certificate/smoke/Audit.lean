import Mathlib
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.Nat.Choose.Basic

namespace LucasCertificate

/-- Each pair contains a prime base and its exponent in the supplied factorization. -/
private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, k) :: rest => q ^ k * factorProduct rest

private def factorChecks (p : ℕ) (a : ZMod p) : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: rest => q.Prime ∧ a ^ ((p - 1) / q) ≠ 1 ∧ factorChecks p a rest

private theorem coversDivisors {p q : ℕ} {a : ZMod p} (hq : q.Prime)
    (fs : List (ℕ × ℕ)) (checks : factorChecks p a fs) (hd : q ∣ factorProduct fs) :
    a ^ ((p - 1) / q) ≠ 1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons pair rest ih =>
    obtain ⟨r, k⟩ := pair
    obtain ⟨hr, hpower, hrest⟩ := checks
    obtain hfirst | hlater := hq.dvd_mul.mp hd
    · have e := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hfirst)
      rw [e]
      exact hpower
    · exact ih hrest hlater

private theorem ofFactors (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (hfac : p - 1 = factorProduct fs) (ha : a ^ (p - 1) = 1)
    (checks : factorChecks p a fs) : p.Prime :=
  lucas_primality p a ha fun _ hq hd => coversDivisors hq fs checks (hfac ▸ hd)

end LucasCertificate

namespace LucasCertificate

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_9901 : Nat.Prime 9901 := by
  apply ofFactors 9901 (2 : ZMod 9901) [(2, 2), (3, 2), (5, 2), (11, 1)]
  · decide
  · change (2 : ZMod 9901) ^ 9900 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (2 : ZMod 9901) ^ 4950 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_3, ?_, ?_⟩
    · change (2 : ZMod 9901) ^ 3300 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_5, ?_, ?_⟩
    · change (2 : ZMod 9901) ^ 1980 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_11, ?_, ?_⟩
    · change (2 : ZMod 9901) ^ 900 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_167 : Nat.Prime 167 := by norm_num

theorem prime_499 : Nat.Prime 499 := by norm_num

theorem prime_166667 : Nat.Prime 166667 := by
  apply ofFactors 166667 (2 : ZMod 166667) [(2, 1), (167, 1), (499, 1)]
  · decide
  · change (2 : ZMod 166667) ^ 166666 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (2 : ZMod 166667) ^ 83333 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_167, ?_, ?_⟩
    · change (2 : ZMod 166667) ^ 998 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_499, ?_, ?_⟩
    · change (2 : ZMod 166667) ^ 334 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_1000003 : Nat.Prime 1000003 := by
  apply ofFactors 1000003 (2 : ZMod 1000003) [(2, 1), (3, 1), (166667, 1)]
  · decide
  · change (2 : ZMod 1000003) ^ 1000002 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (2 : ZMod 1000003) ^ 500001 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_3, ?_, ?_⟩
    · change (2 : ZMod 1000003) ^ 333334 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_166667, ?_, ?_⟩
    · change (2 : ZMod 1000003) ^ 6 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_62423 : Nat.Prime 62423 := by
  apply ofFactors 62423 (5 : ZMod 62423) [(2, 1), (23, 2), (59, 1)]
  · decide
  · change (5 : ZMod 62423) ^ 62422 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (5 : ZMod 62423) ^ 31211 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_23, ?_, ?_⟩
    · change (5 : ZMod 62423) ^ 2714 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_59, ?_, ?_⟩
    · change (5 : ZMod 62423) ^ 1058 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_124847 : Nat.Prime 124847 := by
  apply ofFactors 124847 (5 : ZMod 124847) [(2, 1), (62423, 1)]
  · decide
  · change (5 : ZMod 124847) ^ 124846 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (5 : ZMod 124847) ^ 62423 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_62423, ?_, ?_⟩
    · change (5 : ZMod 124847) ^ 2 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_182041 : Nat.Prime 182041 := by
  apply ofFactors 182041 (13 : ZMod 182041) [(2, 3), (3, 1), (5, 1), (37, 1), (41, 1)]
  · decide
  · change (13 : ZMod 182041) ^ 182040 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (13 : ZMod 182041) ^ 91020 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_3, ?_, ?_⟩
    · change (13 : ZMod 182041) ^ 60680 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_5, ?_, ?_⟩
    · change (13 : ZMod 182041) ^ 36408 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_37, ?_, ?_⟩
    · change (13 : ZMod 182041) ^ 4920 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_41, ?_, ?_⟩
    · change (13 : ZMod 182041) ^ 4440 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_999999999989 : Nat.Prime 999999999989 := by
  apply ofFactors 999999999989 (2 : ZMod 999999999989) [(2, 2), (11, 1), (124847, 1), (182041, 1)]
  · decide
  · change (2 : ZMod 999999999989) ^ 999999999988 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (2 : ZMod 999999999989) ^ 499999999994 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_11, ?_, ?_⟩
    · change (2 : ZMod 999999999989) ^ 90909090908 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_124847, ?_, ?_⟩
    · change (2 : ZMod 999999999989) ^ 8009804 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_182041, ?_, ?_⟩
    · change (2 : ZMod 999999999989) ^ 5493268 ≠ 1
      reduce_mod_char
      decide
    trivial

end LucasCertificate

namespace BinomialCertificate

theorem choose_1000003_5 : Nat.choose 1000003 5 = 8333375000041666624999950000 :=
  (Nat.choose_eq_descFactorial_div_factorial 1000003 5).trans rfl

theorem choose_999999999989_1 : Nat.choose 999999999989 1 = 999999999989 :=
  (Nat.choose_eq_descFactorial_div_factorial 999999999989 1).trans rfl

end BinomialCertificate

namespace TotientCertificate

theorem «factored_1000003_5» : Nat.totient 8333375000041666624999950000 = 1539644920691682816000000000 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 1000003 := LucasCertificate.prime_1000003
  have hf1 : Nat.totient 1000003 = 1000002 := by
    simpa using Nat.totient_prime_pow_succ hp1 0
  have h1 : Nat.totient 1000003 = 1000002 := by
    calc
      Nat.totient 1000003 = Nat.totient (1000003 * 1) := by norm_num
      _ = Nat.totient 1000003 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 1000002 := by rw [hf1, h0]
  have hp2 : Nat.Prime 166667 := LucasCertificate.prime_166667
  have hf2 : Nat.totient 166667 = 166666 := by
    simpa using Nat.totient_prime_pow_succ hp2 0
  have h2 : Nat.totient 166667500001 = 166666333332 := by
    calc
      Nat.totient 166667500001 = Nat.totient (166667 * 1000003) := by norm_num
      _ = Nat.totient 166667 * Nat.totient 1000003 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 166666333332 := by rw [hf2, h1]
  have hp3 : Nat.Prime 9901 := LucasCertificate.prime_9901
  have hf3 : Nat.totient 9901 = 9900 := by
    simpa using Nat.totient_prime_pow_succ hp3 0
  have h3 : Nat.totient 1650174917509901 = 1649996699986800 := by
    calc
      Nat.totient 1650174917509901 = Nat.totient (9901 * 166667500001) := by norm_num
      _ = Nat.totient 9901 * Nat.totient 166667500001 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 1649996699986800 := by rw [hf3, h2]
  have hp4 : Nat.Prime 101 := LucasCertificate.prime_101
  have hf4 : Nat.totient 101 = 100 := by
    simpa using Nat.totient_prime_pow_succ hp4 0
  have h4 : Nat.totient 166667666668500001 = 164999669998680000 := by
    calc
      Nat.totient 166667666668500001 = Nat.totient (101 * 1650174917509901) := by norm_num
      _ = Nat.totient 101 * Nat.totient 1650174917509901 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 164999669998680000 := by rw [hf4, h3]
  have hp5 : Nat.Prime 37 := LucasCertificate.prime_37
  have hf5 : Nat.totient 37 = 36 := by
    simpa using Nat.totient_prime_pow_succ hp5 0
  have h5 : Nat.totient 6166703666734500037 = 5939988119952480000 := by
    calc
      Nat.totient 6166703666734500037 = Nat.totient (37 * 166667666668500001) := by norm_num
      _ = Nat.totient 37 * Nat.totient 166667666668500001 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 5939988119952480000 := by rw [hf5, h4]
  have hp6 : Nat.Prime 13 := LucasCertificate.prime_13
  have hf6 : Nat.totient 13 = 12 := by
    simpa using Nat.totient_prime_pow_succ hp6 0
  have h6 : Nat.totient 80167147667548500481 = 71279857439429760000 := by
    calc
      Nat.totient 80167147667548500481 = Nat.totient (13 * 6166703666734500037) := by norm_num
      _ = Nat.totient 13 * Nat.totient 6166703666734500037 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 71279857439429760000 := by rw [hf6, h5]
  have hp7 : Nat.Prime 11 := LucasCertificate.prime_11
  have hf7 : Nat.totient 11 = 10 := by
    simpa using Nat.totient_prime_pow_succ hp7 0
  have h7 : Nat.totient 881838624343033505291 = 712798574394297600000 := by
    calc
      Nat.totient 881838624343033505291 = Nat.totient (11 * 80167147667548500481) := by norm_num
      _ = Nat.totient 11 * Nat.totient 80167147667548500481 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 712798574394297600000 := by rw [hf7, h6]
  have hp8 : Nat.Prime 7 := LucasCertificate.prime_7
  have hf8 : Nat.totient 7 = 6 := by
    simpa using Nat.totient_prime_pow_succ hp8 0
  have h8 : Nat.totient 6172870370401234537037 = 4276791446365785600000 := by
    calc
      Nat.totient 6172870370401234537037 = Nat.totient (7 * 881838624343033505291) := by norm_num
      _ = Nat.totient 7 * Nat.totient 881838624343033505291 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 4276791446365785600000 := by rw [hf8, h7]
  have hp9 : Nat.Prime 5 := LucasCertificate.prime_5
  have hf9 : Nat.totient 3125 = 2500 := by
    simpa using Nat.totient_prime_pow_succ hp9 4
  have h9 : Nat.totient 19290219907503857928240625 = 10691978615914464000000000 := by
    calc
      Nat.totient 19290219907503857928240625 = Nat.totient (3125 * 6172870370401234537037) := by norm_num
      _ = Nat.totient 3125 * Nat.totient 6172870370401234537037 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 10691978615914464000000000 := by rw [hf9, h8]
  have hp10 : Nat.Prime 3 := LucasCertificate.prime_3
  have hf10 : Nat.totient 27 = 18 := by
    simpa using Nat.totient_prime_pow_succ hp10 2
  have h10 : Nat.totient 520835937502604164062496875 = 192455615086460352000000000 := by
    calc
      Nat.totient 520835937502604164062496875 = Nat.totient (27 * 19290219907503857928240625) := by norm_num
      _ = Nat.totient 27 * Nat.totient 19290219907503857928240625 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 192455615086460352000000000 := by rw [hf10, h9]
  have hp11 : Nat.Prime 2 := LucasCertificate.prime_2
  have hf11 : Nat.totient 16 = 8 := by
    simpa using Nat.totient_prime_pow_succ hp11 3
  have h11 : Nat.totient 8333375000041666624999950000 = 1539644920691682816000000000 := by
    calc
      Nat.totient 8333375000041666624999950000 = Nat.totient (16 * 520835937502604164062496875) := by norm_num
      _ = Nat.totient 16 * Nat.totient 520835937502604164062496875 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 1539644920691682816000000000 := by rw [hf11, h10]
  exact h11

theorem «factored_999999999989_1» : Nat.totient 999999999989 = 999999999988 := by
  have h0 : Nat.totient 1 = 1 := Nat.totient_one
  have hp1 : Nat.Prime 999999999989 := LucasCertificate.prime_999999999989
  have hf1 : Nat.totient 999999999989 = 999999999988 := by
    simpa using Nat.totient_prime_pow_succ hp1 0
  have h1 : Nat.totient 999999999989 = 999999999988 := by
    calc
      Nat.totient 999999999989 = Nat.totient (999999999989 * 1) := by norm_num
      _ = Nat.totient 999999999989 * Nat.totient 1 :=
        Nat.totient_mul (by norm_num [Nat.Coprime])
      _ = 999999999988 := by rw [hf1, h0]
  exact h1

end TotientCertificate

namespace ArithmeticCertificate

theorem totient_choose_1000003_5 : Nat.totient (Nat.choose 1000003 5) = 1539644920691682816000000000 :=
  (congrArg Nat.totient BinomialCertificate.choose_1000003_5).trans
    TotientCertificate.factored_1000003_5

theorem totient_choose_999999999989_1 : Nat.totient (Nat.choose 999999999989 1) = 999999999988 :=
  (congrArg Nat.totient BinomialCertificate.choose_999999999989_1).trans
    TotientCertificate.factored_999999999989_1

end ArithmeticCertificate

#print axioms _root_.ArithmeticCertificate.totient_choose_1000003_5
#print axioms _root_.ArithmeticCertificate.totient_choose_999999999989_1
