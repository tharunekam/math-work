import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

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

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_998244353 : Nat.Prime 998244353 := by
  apply ofFactors 998244353 (3 : ZMod 998244353) [(2, 23), (7, 1), (17, 1)]
  · decide
  · change (3 : ZMod 998244353) ^ 998244352 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (3 : ZMod 998244353) ^ 499122176 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_7, ?_, ?_⟩
    · change (3 : ZMod 998244353) ^ 142606336 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_17, ?_, ?_⟩
    · change (3 : ZMod 998244353) ^ 58720256 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_148721 : Nat.Prime 148721 := by
  apply ofFactors 148721 (6 : ZMod 148721) [(2, 4), (5, 1), (11, 1), (13, 2)]
  · decide
  · change (6 : ZMod 148721) ^ 148720 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (6 : ZMod 148721) ^ 74360 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_5, ?_, ?_⟩
    · change (6 : ZMod 148721) ^ 29744 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_11, ?_, ?_⟩
    · change (6 : ZMod 148721) ^ 13520 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_13, ?_, ?_⟩
    · change (6 : ZMod 148721) ^ 11440 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_500000003 : Nat.Prime 500000003 := by
  apply ofFactors 500000003 (2 : ZMod 500000003) [(2, 1), (41, 2), (148721, 1)]
  · decide
  · change (2 : ZMod 500000003) ^ 500000002 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (2 : ZMod 500000003) ^ 250000001 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_41, ?_, ?_⟩
    · change (2 : ZMod 500000003) ^ 12195122 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_148721, ?_, ?_⟩
    · change (2 : ZMod 500000003) ^ 3362 ≠ 1
      reduce_mod_char
      decide
    trivial

theorem prime_1000000007 : Nat.Prime 1000000007 := by
  apply ofFactors 1000000007 (5 : ZMod 1000000007) [(2, 1), (500000003, 1)]
  · decide
  · change (5 : ZMod 1000000007) ^ 1000000006 = 1
    reduce_mod_char
  ·
    refine ⟨prime_2, ?_, ?_⟩
    · change (5 : ZMod 1000000007) ^ 500000003 ≠ 1
      reduce_mod_char
      decide
    refine ⟨prime_500000003, ?_, ?_⟩
    · change (5 : ZMod 1000000007) ^ 2 ≠ 1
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

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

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
