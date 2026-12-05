import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! A concrete endpoint for Erdős 647 with a verified passing prefix.
The primality certificates below exhibit an element of full order modulo each
large prime. All modular powers are reduced using proofs of binary modular
exponentiation. The divisor counts follow from multiplicativity on coprime
prime powers. -/

open ArithmeticFunction.sigma

namespace W49.Erdos647TwelvePass

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The index is a certified product of prime powers. Each distinct prime q
    in the product rules out the exponent (p−1)/q for this Lucas witness. -/
private inductive LucasFactors (p : ℕ) (a : ZMod p) : ℕ → Prop
  | one : LucasFactors p a 1
  | mul {q rest : ℕ} (e : ℕ) (hq : q.Prime) (hw : a ^ ((p - 1) / q) ≠ 1)
      (tail : LucasFactors p a rest) : LucasFactors p a (q ^ e * rest)

private theorem covers {p m : ℕ} {a : ZMod p} (fs : LucasFactors p a m)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ m) : a ^ ((p - 1) / r) ≠ 1 := by
  revert hd
  induction fs with
  | one => exact fun hd => (hr.not_dvd_one hd).elim
  | mul e hq hw tail ih =>
    intro hd
    rcases hr.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
      exact hw
    · exact ih h

private theorem prime_of_witness {p : ℕ} {a : ZMod p} (ha : a ^ (p - 1) = 1)
    (fs : LucasFactors p a (p - 1)) : p.Prime :=
  lucas_primality p a ha (fun _ hq hd => covers fs hq hd)

private theorem primality_2 : Nat.Prime 2 := by
  norm_num

private theorem primality_3 : Nat.Prime 3 := by
  norm_num

private theorem primality_5 : Nat.Prime 5 := by
  norm_num

private theorem primality_7 : Nat.Prime 7 := by
  norm_num

private theorem primality_11 : Nat.Prime 11 := by
  norm_num

private theorem primality_13 : Nat.Prime 13 := by
  norm_num

private theorem primality_17 : Nat.Prime 17 := by
  norm_num

private theorem primality_19 : Nat.Prime 19 := by
  norm_num

private theorem primality_23 : Nat.Prime 23 := by
  norm_num

private theorem primality_41 : Nat.Prime 41 := by
  norm_num

private theorem primality_43 : Nat.Prime 43 := by
  norm_num

private theorem primality_47 : Nat.Prime 47 := by
  norm_num

private theorem primality_61 : Nat.Prime 61 := by
  norm_num

private theorem primality_107 : Nat.Prime 107 := by
  norm_num

private theorem primality_131 : Nat.Prime 131 := by
  norm_num

private theorem primality_149 : Nat.Prime 149 := by
  norm_num

private theorem primality_179 : Nat.Prime 179 := by
  norm_num

private theorem primality_199 : Nat.Prime 199 := by
  norm_num

private theorem primality_257 : Nat.Prime 257 := by
  norm_num

private theorem primality_269 : Nat.Prime 269 := by
  norm_num

private theorem primality_353 : Nat.Prime 353 := by
  norm_num

private theorem primality_367 : Nat.Prime 367 := by
  norm_num

private theorem primality_379 : Nat.Prime 379 := by
  norm_num

private theorem primality_449 : Nat.Prime 449 := by
  norm_num

private theorem primality_491 : Nat.Prime 491 := by
  norm_num

private theorem primality_499 : Nat.Prime 499 := by
  norm_num

private theorem primality_503 : Nat.Prime 503 := by
  norm_num

private theorem primality_547 : Nat.Prime 547 := by
  norm_num

private theorem primality_643 : Nat.Prime 643 := by
  norm_num

private theorem primality_809 : Nat.Prime 809 := by
  norm_num

private theorem primality_1499 : Nat.Prime 1499 := by
  norm_num

private theorem primality_1933 : Nat.Prime 1933 := by
  norm_num

private theorem primality_2309 : Nat.Prime 2309 := by
  norm_num

private theorem primality_3089 : Nat.Prime 3089 := by
  norm_num

private theorem primality_3727 : Nat.Prime 3727 := by
  norm_num

private theorem primality_3797 : Nat.Prime 3797 := by
  norm_num

private theorem primality_4217 : Nat.Prime 4217 := by
  norm_num

private theorem primality_4421 : Nat.Prime 4421 := by
  norm_num

private theorem primality_4463 : Nat.Prime 4463 := by
  norm_num

private theorem primality_5623 : Nat.Prime 5623 := by
  norm_num

private theorem primality_5807 : Nat.Prime 5807 := by
  norm_num

private theorem primality_5827 : Nat.Prime 5827 := by
  norm_num

private theorem primality_6599 : Nat.Prime 6599 := by
  norm_num

private theorem primality_8363 : Nat.Prime 8363 := by
  norm_num

private theorem primality_11923 : Nat.Prime 11923 := by
  norm_num

private theorem primality_13781 : Nat.Prime 13781 := by
  norm_num

private theorem primality_15269 : Nat.Prime 15269 := by
  norm_num

private theorem primality_15791 : Nat.Prime 15791 := by
  norm_num

private theorem primality_18523 : Nat.Prime 18523 := by
  norm_num

private theorem primality_29569 : Nat.Prime 29569 := by
  apply prime_of_witness (a := (17 : ZMod 29569))
  · change (17 : ZMod 29569) ^ 29568 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 231) 7 primality_2 ?_ ?_
    · change (17 : ZMod 29569) ^ 14784 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 77) 1 primality_3 ?_ ?_
    · change (17 : ZMod 29569) ^ 9856 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 11) 1 primality_7 ?_ ?_
    · change (17 : ZMod 29569) ^ 4224 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 1) 1 primality_11 ?_ ?_
    · change (17 : ZMod 29569) ^ 2688 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_51419 : Nat.Prime 51419 := by
  apply prime_of_witness (a := (2 : ZMod 51419))
  · change (2 : ZMod 51419) ^ 51418 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 25709) 1 primality_2 ?_ ?_
    · change (2 : ZMod 51419) ^ 25709 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 47) (rest := 547) 1 primality_47 ?_ ?_
    · change (2 : ZMod 51419) ^ 1094 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 547) (rest := 1) 1 primality_547 ?_ ?_
    · change (2 : ZMod 51419) ^ 94 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_52313 : Nat.Prime 52313 := by
  apply prime_of_witness (a := (3 : ZMod 52313))
  · change (3 : ZMod 52313) ^ 52312 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 6539) 3 primality_2 ?_ ?_
    · change (3 : ZMod 52313) ^ 26156 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 503) 1 primality_13 ?_ ?_
    · change (3 : ZMod 52313) ^ 4024 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 503) (rest := 1) 1 primality_503 ?_ ?_
    · change (3 : ZMod 52313) ^ 104 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_87743 : Nat.Prime 87743 := by
  apply prime_of_witness (a := (5 : ZMod 87743))
  · change (5 : ZMod 87743) ^ 87742 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 43871) 1 primality_2 ?_ ?_
    · change (5 : ZMod 87743) ^ 43871 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 2309) 1 primality_19 ?_ ?_
    · change (5 : ZMod 87743) ^ 4618 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2309) (rest := 1) 1 primality_2309 ?_ ?_
    · change (5 : ZMod 87743) ^ 38 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_189493 : Nat.Prime 189493 := by
  apply prime_of_witness (a := (2 : ZMod 189493))
  · change (2 : ZMod 189493) ^ 189492 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 47373) 2 primality_2 ?_ ?_
    · change (2 : ZMod 189493) ^ 94746 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 15791) 1 primality_3 ?_ ?_
    · change (2 : ZMod 189493) ^ 63164 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 15791) (rest := 1) 1 primality_15791 ?_ ?_
    · change (2 : ZMod 189493) ^ 12 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_197971 : Nat.Prime 197971 := by
  apply prime_of_witness (a := (10 : ZMod 197971))
  · change (10 : ZMod 197971) ^ 197970 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 98985) 1 primality_2 ?_ ?_
    · change (10 : ZMod 197971) ^ 98985 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 32995) 1 primality_3 ?_ ?_
    · change (10 : ZMod 197971) ^ 65990 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 6599) 1 primality_5 ?_ ?_
    · change (10 : ZMod 197971) ^ 39594 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6599) (rest := 1) 1 primality_6599 ?_ ?_
    · change (10 : ZMod 197971) ^ 30 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_650519 : Nat.Prime 650519 := by
  apply prime_of_witness (a := (7 : ZMod 650519))
  · change (7 : ZMod 650519) ^ 650518 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 325259) 1 primality_2 ?_ ?_
    · change (7 : ZMod 650519) ^ 325259 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 29569) 1 primality_11 ?_ ?_
    · change (7 : ZMod 650519) ^ 59138 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29569) (rest := 1) 1 primality_29569 ?_ ?_
    · change (7 : ZMod 650519) ^ 22 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_807383 : Nat.Prime 807383 := by
  apply prime_of_witness (a := (5 : ZMod 807383))
  · change (5 : ZMod 807383) ^ 807382 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 403691) 1 primality_2 ?_ ?_
    · change (5 : ZMod 807383) ^ 403691 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 499) (rest := 809) 1 primality_499 ?_ ?_
    · change (5 : ZMod 807383) ^ 1618 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 809) (rest := 1) 1 primality_809 ?_ ?_
    · change (5 : ZMod 807383) ^ 998 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1225687 : Nat.Prime 1225687 := by
  apply prime_of_witness (a := (7 : ZMod 1225687))
  · change (7 : ZMod 1225687) ^ 1225686 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 612843) 1 primality_2 ?_ ?_
    · change (7 : ZMod 1225687) ^ 612843 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 204281) 1 primality_3 ?_ ?_
    · change (7 : ZMod 1225687) ^ 408562 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 4169) 2 primality_7 ?_ ?_
    · change (7 : ZMod 1225687) ^ 175098 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 379) 1 primality_11 ?_ ?_
    · change (7 : ZMod 1225687) ^ 111426 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 379) (rest := 1) 1 primality_379 ?_ ?_
    · change (7 : ZMod 1225687) ^ 3234 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1281941 : Nat.Prime 1281941 := by
  apply prime_of_witness (a := (7 : ZMod 1281941))
  · change (7 : ZMod 1281941) ^ 1281940 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 320485) 2 primality_2 ?_ ?_
    · change (7 : ZMod 1281941) ^ 640970 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 64097) 1 primality_5 ?_ ?_
    · change (7 : ZMod 1281941) ^ 256388 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 5827) 1 primality_11 ?_ ?_
    · change (7 : ZMod 1281941) ^ 116540 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5827) (rest := 1) 1 primality_5827 ?_ ?_
    · change (7 : ZMod 1281941) ^ 220 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2015509 : Nat.Prime 2015509 := by
  apply prime_of_witness (a := (6 : ZMod 2015509))
  · change (6 : ZMod 2015509) ^ 2015508 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 503877) 2 primality_2 ?_ ?_
    · change (6 : ZMod 2015509) ^ 1007754 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 167959) 1 primality_3 ?_ ?_
    · change (6 : ZMod 2015509) ^ 671836 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 15269) 1 primality_11 ?_ ?_
    · change (6 : ZMod 2015509) ^ 183228 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 15269) (rest := 1) 1 primality_15269 ?_ ?_
    · change (6 : ZMod 2015509) ^ 132 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_6581633 : Nat.Prime 6581633 := by
  apply prime_of_witness (a := (3 : ZMod 6581633))
  · change (3 : ZMod 6581633) ^ 6581632 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 51419) 7 primality_2 ?_ ?_
    · change (3 : ZMod 6581633) ^ 3290816 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 51419) (rest := 1) 1 primality_51419 ?_ ?_
    · change (3 : ZMod 6581633) ^ 128 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_6636769 : Nat.Prime 6636769 := by
  apply prime_of_witness (a := (7 : ZMod 6636769))
  · change (7 : ZMod 6636769) ^ 6636768 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 207399) 5 primality_2 ?_ ?_
    · change (7 : ZMod 6636769) ^ 3318384 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 69133) 1 primality_3 ?_ ?_
    · change (7 : ZMod 6636769) ^ 2212256 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 257) (rest := 269) 1 primality_257 ?_ ?_
    · change (7 : ZMod 6636769) ^ 25824 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 269) (rest := 1) 1 primality_269 ?_ ?_
    · change (7 : ZMod 6636769) ^ 24672 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_15026911 : Nat.Prime 15026911 := by
  apply prime_of_witness (a := (3 : ZMod 15026911))
  · change (3 : ZMod 15026911) ^ 15026910 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 7513455) 1 primality_2 ?_ ?_
    · change (3 : ZMod 15026911) ^ 7513455 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 2504485) 1 primality_3 ?_ ?_
    · change (3 : ZMod 15026911) ^ 5008970 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 500897) 1 primality_5 ?_ ?_
    · change (3 : ZMod 15026911) ^ 3005382 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 26363) 1 primality_19 ?_ ?_
    · change (3 : ZMod 15026911) ^ 790890 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 41) (rest := 643) 1 primality_41 ?_ ?_
    · change (3 : ZMod 15026911) ^ 366510 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 643) (rest := 1) 1 primality_643 ?_ ?_
    · change (3 : ZMod 15026911) ^ 23370 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_16828687 : Nat.Prime 16828687 := by
  apply prime_of_witness (a := (3 : ZMod 16828687))
  · change (3 : ZMod 16828687) ^ 16828686 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8414343) 1 primality_2 ?_ ?_
    · change (3 : ZMod 16828687) ^ 8414343 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 934927) 2 primality_3 ?_ ?_
    · change (3 : ZMod 16828687) ^ 5609562 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 133561) 1 primality_7 ?_ ?_
    · change (3 : ZMod 16828687) ^ 2404098 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 23) (rest := 5807) 1 primality_23 ?_ ?_
    · change (3 : ZMod 16828687) ^ 731682 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5807) (rest := 1) 1 primality_5807 ?_ ?_
    · change (3 : ZMod 16828687) ^ 2898 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_66536051 : Nat.Prime 66536051 := by
  apply prime_of_witness (a := (7 : ZMod 66536051))
  · change (7 : ZMod 66536051) ^ 66536050 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 33268025) 1 primality_2 ?_ ?_
    · change (7 : ZMod 66536051) ^ 33268025 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 1330721) 2 primality_5 ?_ ?_
    · change (7 : ZMod 66536051) ^ 13307210 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 190103) 1 primality_7 ?_ ?_
    · change (7 : ZMod 66536051) ^ 9505150 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43) (rest := 4421) 1 primality_43 ?_ ?_
    · change (7 : ZMod 66536051) ^ 1547350 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4421) (rest := 1) 1 primality_4421 ?_ ?_
    · change (7 : ZMod 66536051) ^ 15050 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_74603509 : Nat.Prime 74603509 := by
  apply prime_of_witness (a := (6 : ZMod 74603509))
  · change (6 : ZMod 74603509) ^ 74603508 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 18650877) 2 primality_2 ?_ ?_
    · change (6 : ZMod 74603509) ^ 37301754 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 6216959) 1 primality_3 ?_ ?_
    · change (6 : ZMod 74603509) ^ 24867836 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 888137) 1 primality_7 ?_ ?_
    · change (6 : ZMod 74603509) ^ 10657644 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 199) (rest := 4463) 1 primality_199 ?_ ?_
    · change (6 : ZMod 74603509) ^ 374892 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4463) (rest := 1) 1 primality_4463 ?_ ?_
    · change (6 : ZMod 74603509) ^ 16716 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_384582301 : Nat.Prime 384582301 := by
  apply prime_of_witness (a := (17 : ZMod 384582301))
  · change (17 : ZMod 384582301) ^ 384582300 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 96145575) 2 primality_2 ?_ ?_
    · change (17 : ZMod 384582301) ^ 192291150 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 32048525) 1 primality_3 ?_ ?_
    · change (17 : ZMod 384582301) ^ 128194100 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 1281941) 2 primality_5 ?_ ?_
    · change (17 : ZMod 384582301) ^ 76916460 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1281941) (rest := 1) 1 primality_1281941 ?_ ?_
    · change (17 : ZMod 384582301) ^ 300 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_428805187 : Nat.Prime 428805187 := by
  apply prime_of_witness (a := (2 : ZMod 428805187))
  · change (2 : ZMod 428805187) ^ 428805186 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 214402593) 1 primality_2 ?_ ?_
    · change (2 : ZMod 428805187) ^ 214402593 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 71467531) 1 primality_3 ?_ ?_
    · change (2 : ZMod 428805187) ^ 142935062 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 197971) 2 primality_19 ?_ ?_
    · change (2 : ZMod 428805187) ^ 22568694 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 197971) (rest := 1) 1 primality_197971 ?_ ?_
    · change (2 : ZMod 428805187) ^ 2166 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_464573831 : Nat.Prime 464573831 := by
  apply prime_of_witness (a := (7 : ZMod 464573831))
  · change (7 : ZMod 464573831) ^ 464573830 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 232286915) 1 primality_2 ?_ ?_
    · change (7 : ZMod 464573831) ^ 232286915 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 46457383) 1 primality_5 ?_ ?_
    · change (7 : ZMod 464573831) ^ 92914766 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 6636769) 1 primality_7 ?_ ?_
    · change (7 : ZMod 464573831) ^ 66367690 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6636769) (rest := 1) 1 primality_6636769 ?_ ?_
    · change (7 : ZMod 464573831) ^ 70 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_3716590649 : Nat.Prime 3716590649 := by
  apply prime_of_witness (a := (3 : ZMod 3716590649))
  · change (3 : ZMod 3716590649) ^ 3716590648 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 464573831) 3 primality_2 ?_ ?_
    · change (3 : ZMod 3716590649) ^ 1858295324 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 464573831) (rest := 1) 1 primality_464573831 ?_ ?_
    · change (3 : ZMod 3716590649) ^ 8 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_65837726953 : Nat.Prime 65837726953 := by
  apply prime_of_witness (a := (7 : ZMod 65837726953))
  · change (7 : ZMod 65837726953) ^ 65837726952 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8229715869) 3 primality_2 ?_ ?_
    · change (7 : ZMod 65837726953) ^ 32918863476 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 2743238623) 1 primality_3 ?_ ?_
    · change (7 : ZMod 65837726953) ^ 21945908984 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4217) (rest := 650519) 1 primality_4217 ?_ ?_
    · change (7 : ZMod 65837726953) ^ 15612456 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 650519) (rest := 1) 1 primality_650519 ?_ ?_
    · change (7 : ZMod 65837726953) ^ 101208 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_6652697261711 : Nat.Prime 6652697261711 := by
  apply prime_of_witness (a := (7 : ZMod 6652697261711))
  · change (7 : ZMod 6652697261711) ^ 6652697261710 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3326348630855) 1 primality_2 ?_ ?_
    · change (7 : ZMod 6652697261711) ^ 3326348630855 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 665269726171) 1 primality_5 ?_ ?_
    · change (7 : ZMod 6652697261711) ^ 1330539452342 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 179) (rest := 3716590649) 1 primality_179 ?_ ?_
    · change (7 : ZMod 6652697261711) ^ 37165906490 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3716590649) (rest := 1) 1 primality_3716590649 ?_ ?_
    · change (7 : ZMod 6652697261711) ^ 1790 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_11296598165729 : Nat.Prime 11296598165729 := by
  apply prime_of_witness (a := (3 : ZMod 11296598165729))
  · change (3 : ZMod 11296598165729) ^ 11296598165728 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 353018692679) 5 primality_2 ?_ ?_
    · change (3 : ZMod 11296598165729) ^ 5648299082864 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 149) (rest := 2369252971) 1 primality_149 ?_ ?_
    · change (3 : ZMod 11296598165729) ^ 75816095072 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1933) (rest := 1225687) 1 primality_1933 ?_ ?_
    · change (3 : ZMod 11296598165729) ^ 5844075616 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1225687) (rest := 1) 1 primality_1225687 ?_ ?_
    · change (3 : ZMod 11296598165729) ^ 9216544 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2637792305399857 : Nat.Prime 2637792305399857 := by
  apply prime_of_witness (a := (5 : ZMod 2637792305399857))
  · change (5 : ZMod 2637792305399857) ^ 2637792305399856 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 164862019087491) 4 primality_2 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 1318896152699928 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 54954006362497) 1 primality_3 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 879264101799952 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 4995818760227) 1 primality_11 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 239799300490896 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 449) (rest := 11126545123) 1 primality_449 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 5874815824944 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13781) (rest := 807383) 1 primality_13781 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 191407902576 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 807383) (rest := 1) 1 primality_807383 ?_ ?_
    · change (5 : ZMod 2637792305399857) ^ 3267089232 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_65667847090458091 : Nat.Prime 65667847090458091 := by
  apply prime_of_witness (a := (2 : ZMod 65667847090458091))
  · change (2 : ZMod 65667847090458091) ^ 65667847090458090 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 32833923545229045) 1 primality_2 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 32833923545229045 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 10944641181743015) 1 primality_3 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 21889282363486030 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 2188928236348603) 1 primality_5 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 13133569418091618 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1499) (rest := 1460258996897) 1 primality_1499 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 43807769906910 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3797) (rest := 384582301) 1 primality_3797 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 17294666075970 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 384582301) (rest := 1) 1 primality_384582301 ?_ ?_
    · change (2 : ZMod 65667847090458091) ^ 170751090 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_859351297011879101 : Nat.Prime 859351297011879101 := by
  apply prime_of_witness (a := (2 : ZMod 859351297011879101))
  · change (2 : ZMod 859351297011879101) ^ 859351297011879100 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 214837824252969775) 2 primality_2 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 429675648505939550 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 8593512970118791) 2 primality_5 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 171870259402375820 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 781228451828981) 1 primality_11 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 78122845182898100 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 60094496294537) 1 primality_13 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 66103945923990700 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 23) (rest := 2612804186719) 1 primality_23 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 37363099870081700 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 107) (rest := 24418730717) 1 primality_107 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 8031320532821300 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 367) (rest := 66536051) 1 primality_367 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 2341556667607300 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 66536051) (rest := 1) 1 primality_66536051 ?_ ?_
    · change (2 : ZMod 859351297011879101) ^ 12915574100 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2264363069750379461 : Nat.Prime 2264363069750379461 := by
  apply prime_of_witness (a := (2 : ZMod 2264363069750379461))
  · change (2 : ZMod 2264363069750379461) ^ 2264363069750379460 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 566090767437594865) 2 primality_2 ?_ ?_
    · change (2 : ZMod 2264363069750379461) ^ 1132181534875189730 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 113218153487518973) 1 primality_5 ?_ ?_
    · change (2 : ZMod 2264363069750379461) ^ 452872613950075892 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 131) (rest := 864260713645183) 1 primality_131 ?_ ?_
    · change (2 : ZMod 2264363069750379461) ^ 17285214272903660 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2015509) (rest := 428805187) 1 primality_2015509 ?_ ?_
    · change (2 : ZMod 2264363069750379461) ^ 1123469589940 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 428805187) (rest := 1) 1 primality_428805187 ?_ ?_
    · change (2 : ZMod 2264363069750379461) ^ 5280633580 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_128902694551781865151 : Nat.Prime 128902694551781865151 := by
  apply prime_of_witness (a := (6 : ZMod 128902694551781865151))
  · change (6 : ZMod 128902694551781865151) ^ 128902694551781865150 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 64451347275890932575) 1 primality_2 ?_ ?_
    · change (6 : ZMod 128902694551781865151) ^ 64451347275890932575 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 21483782425296977525) 1 primality_3 ?_ ?_
    · change (6 : ZMod 128902694551781865151) ^ 42967564850593955050 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 859351297011879101) 2 primality_5 ?_ ?_
    · change (6 : ZMod 128902694551781865151) ^ 25780538910356373030 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 859351297011879101) (rest := 1) 1 primality_859351297011879101 ?_ ?_
    · change (6 : ZMod 128902694551781865151) ^ 150 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_516995356252950424453 : Nat.Prime 516995356252950424453 := by
  apply prime_of_witness (a := (2 : ZMod 516995356252950424453))
  · change (2 : ZMod 516995356252950424453) ^ 516995356252950424452 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 129248839063237606113) 2 primality_2 ?_ ?_
    · change (2 : ZMod 516995356252950424453) ^ 258497678126475212226 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 43082946354412535371) 1 primality_3 ?_ ?_
    · change (2 : ZMod 516995356252950424453) ^ 172331785417650141484 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 87743) (rest := 491012916750197) 1 primality_87743 ?_ ?_
    · change (2 : ZMod 516995356252950424453) ^ 5892155001002364 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6581633) (rest := 74603509) 1 primality_6581633 ?_ ?_
    · change (2 : ZMod 516995356252950424453) ^ 78551228282244 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 74603509) (rest := 1) 1 primality_74603509 ?_ ?_
    · change (2 : ZMod 516995356252950424453) ^ 6929906691828 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_350398772653999679677267 : Nat.Prime 350398772653999679677267 := by
  apply prime_of_witness (a := (2 : ZMod 350398772653999679677267))
  · change (2 : ZMod 350398772653999679677267) ^ 350398772653999679677266 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 175199386326999839838633) 1 primality_2 ?_ ?_
    · change (2 : ZMod 350398772653999679677267) ^ 175199386326999839838633 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 58399795442333279946211) 1 primality_3 ?_ ?_
    · change (2 : ZMod 350398772653999679677267) ^ 116799590884666559892422 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 3435282084843134114483) 1 primality_17 ?_ ?_
    · change (2 : ZMod 350398772653999679677267) ^ 20611692509058804686898 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 52313) (rest := 65667847090458091) 1 primality_52313 ?_ ?_
    · change (2 : ZMod 350398772653999679677267) ^ 6698120403226725282 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 65667847090458091) (rest := 1) 1 primality_65667847090458091 ?_ ?_
    · change (2 : ZMod 350398772653999679677267) ^ 5335926 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_364998721514582999663819 : Nat.Prime 364998721514582999663819 := by
  apply prime_of_witness (a := (2 : ZMod 364998721514582999663819))
  · change (2 : ZMod 364998721514582999663819) ^ 364998721514582999663818 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 182499360757291499831909) 1 primality_2 ?_ ?_
    · change (2 : ZMod 364998721514582999663819) ^ 182499360757291499831909 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 353) (rest := 516995356252950424453) 1 primality_353 ?_ ?_
    · change (2 : ZMod 364998721514582999663819) ^ 1033990712505900848906 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 516995356252950424453) (rest := 1) 1 primality_516995356252950424453 ?_ ?_
    · change (2 : ZMod 364998721514582999663819) ^ 706 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_729997443029165999327639 : Nat.Prime 729997443029165999327639 := by
  apply prime_of_witness (a := (17 : ZMod 729997443029165999327639))
  · change (17 : ZMod 729997443029165999327639) ^ 729997443029165999327638 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 364998721514582999663819) 1 primality_2 ?_ ?_
    · change (17 : ZMod 729997443029165999327639) ^ 364998721514582999663819 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 364998721514582999663819) (rest := 1) 1 primality_364998721514582999663819 ?_ ?_
    · change (17 : ZMod 729997443029165999327639) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_796360846940908362902879 : Nat.Prime 796360846940908362902879 := by
  apply prime_of_witness (a := (17 : ZMod 796360846940908362902879))
  · change (17 : ZMod 796360846940908362902879) ^ 796360846940908362902878 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 398180423470454181451439) 1 primality_2 ?_ ?_
    · change (17 : ZMod 796360846940908362902879) ^ 398180423470454181451439 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3089) (rest := 128902694551781865151) 1 primality_3089 ?_ ?_
    · change (17 : ZMod 796360846940908362902879) ^ 257805389103563730302 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 128902694551781865151) (rest := 1) 1 primality_128902694551781865151 ?_ ?_
    · change (17 : ZMod 796360846940908362902879) ^ 6178 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_875996931634999199193167 : Nat.Prime 875996931634999199193167 := by
  apply prime_of_witness (a := (5 : ZMod 875996931634999199193167))
  · change (5 : ZMod 875996931634999199193167) ^ 875996931634999199193166 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 437998465817499599596583) 1 primality_2 ?_ ?_
    · change (5 : ZMod 875996931634999199193167) ^ 437998465817499599596583 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 65837726953) (rest := 6652697261711) 1 primality_65837726953 ?_ ?_
    · change (5 : ZMod 875996931634999199193167) ^ 13305394523422 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6652697261711) (rest := 1) 1 primality_6652697261711 ?_ ?_
    · change (5 : ZMod 875996931634999199193167) ^ 131675453906 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_973329924038887999103519 : Nat.Prime 973329924038887999103519 := by
  apply prime_of_witness (a := (53 : ZMod 973329924038887999103519))
  · change (53 : ZMod 973329924038887999103519) ^ 973329924038887999103518 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 486664962019443999551759) 1 primality_2 ?_ ?_
    · change (53 : ZMod 973329924038887999103519) ^ 486664962019443999551759 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 61) (rest := 7978114131466295074619) 1 primality_61 ?_ ?_
    · change (53 : ZMod 973329924038887999103519) ^ 15956228262932590149238 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3727) (rest := 2140626276218485397) 1 primality_3727 ?_ ?_
    · change (53 : ZMod 973329924038887999103519) ^ 261156405698655218434 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 189493) (rest := 11296598165729) 1 primality_189493 ?_ ?_
    · change (53 : ZMod 973329924038887999103519) ^ 5136495406367981926 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11296598165729) (rest := 1) 1 primality_11296598165729 ?_ ?_
    · change (53 : ZMod 973329924038887999103519) ^ 86161330142 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1094996164543748998991459 : Nat.Prime 1094996164543748998991459 := by
  apply prime_of_witness (a := (2 : ZMod 1094996164543748998991459))
  · change (2 : ZMod 1094996164543748998991459) ^ 1094996164543748998991458 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 547498082271874499495729) 1 primality_2 ?_ ?_
    · change (2 : ZMod 1094996164543748998991459) ^ 547498082271874499495729 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43) (rest := 12732513541206383709203) 1 primality_43 ?_ ?_
    · change (2 : ZMod 1094996164543748998991459) ^ 25465027082412767418406 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5623) (rest := 2264363069750379461) 1 primality_5623 ?_ ?_
    · change (2 : ZMod 1094996164543748998991459) ^ 194735223998532633646 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2264363069750379461) (rest := 1) 1 primality_2264363069750379461 ?_ ?_
    · change (2 : ZMod 1094996164543748998991459) ^ 483578 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1251424188049998855990239 : Nat.Prime 1251424188049998855990239 := by
  apply prime_of_witness (a := (7 : ZMod 1251424188049998855990239))
  · change (7 : ZMod 1251424188049998855990239) ^ 1251424188049998855990238 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 625712094024999427995119) 1 primality_2 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 625712094024999427995119 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 41) (rest := 15261270585975595804759) 1 primality_41 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 30522541171951191609518 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 491) (rest := 31082017486712007749) 1 primality_491 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 2548725433910384635418 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 8363) (rest := 3716610963375823) 1 primality_8363 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 149638190607437385626 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11923) (rest := 311717769301) 1 primality_11923 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 104958834861192556906 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 18523) (rest := 16828687) 1 primality_18523 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 67560556500026931706 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 16828687) (rest := 1) 1 primality_16828687 ?_ ?_
    · change (7 : ZMod 1251424188049998855990239) ^ 74362556511390274 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1459994886058331998655279 : Nat.Prime 1459994886058331998655279 := by
  apply prime_of_witness (a := (41 : ZMod 1459994886058331998655279))
  · change (41 : ZMod 1459994886058331998655279) ^ 1459994886058331998655278 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 729997443029165999327639) 1 primality_2 ?_ ?_
    · change (41 : ZMod 1459994886058331998655279) ^ 729997443029165999327639 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 729997443029165999327639) (rest := 1) 1 primality_729997443029165999327639 ?_ ?_
    · change (41 : ZMod 1459994886058331998655279) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2189992329087497997982919 : Nat.Prime 2189992329087497997982919 := by
  apply prime_of_witness (a := (47 : ZMod 2189992329087497997982919))
  · change (47 : ZMod 2189992329087497997982919) ^ 2189992329087497997982918 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1094996164543748998991459) 1 primality_2 ?_ ?_
    · change (47 : ZMod 2189992329087497997982919) ^ 1094996164543748998991459 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1094996164543748998991459) (rest := 1) 1 primality_1094996164543748998991459 ?_ ?_
    · change (47 : ZMod 2189992329087497997982919) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2919989772116663997310559 : Nat.Prime 2919989772116663997310559 := by
  apply prime_of_witness (a := (47 : ZMod 2919989772116663997310559))
  · change (47 : ZMod 2919989772116663997310559) ^ 2919989772116663997310558 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1459994886058331998655279) 1 primality_2 ?_ ?_
    · change (47 : ZMod 2919989772116663997310559) ^ 1459994886058331998655279 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1459994886058331998655279) (rest := 1) 1 primality_1459994886058331998655279 ?_ ?_
    · change (47 : ZMod 2919989772116663997310559) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_4379984658174995995965839 : Nat.Prime 4379984658174995995965839 := by
  apply prime_of_witness (a := (17 : ZMod 4379984658174995995965839))
  · change (17 : ZMod 4379984658174995995965839) ^ 4379984658174995995965838 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2189992329087497997982919) 1 primality_2 ?_ ?_
    · change (17 : ZMod 4379984658174995995965839) ^ 2189992329087497997982919 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2189992329087497997982919) (rest := 1) 1 primality_2189992329087497997982919 ?_ ?_
    · change (17 : ZMod 4379984658174995995965839) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_8759969316349991991931679 : Nat.Prime 8759969316349991991931679 := by
  apply prime_of_witness (a := (17 : ZMod 8759969316349991991931679))
  · change (17 : ZMod 8759969316349991991931679) ^ 8759969316349991991931678 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4379984658174995995965839) 1 primality_2 ?_ ?_
    · change (17 : ZMod 8759969316349991991931679) ^ 4379984658174995995965839 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4379984658174995995965839) (rest := 1) 1 primality_4379984658174995995965839 ?_ ?_
    · change (17 : ZMod 8759969316349991991931679) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem count_prime_power_mul {p e m c : ℕ} (hp : p.Prime)
    (hm : (p ^ e).Coprime m) (hc : σ 0 m = c) :
    σ 0 (p ^ e * m) = (e + 1) * c := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, hc]

/-- The endpoint checked by this certificate. -/
abbrev nearMiss : ℕ := 8759969316349991991931680

/-- Exact divisor count at offset 1. -/
theorem offset_1 : σ 0 (nearMiss - 1) = 2 := by
  apply count_prime_power_mul (p := 8759969316349991991931679) (e := 1) (m := 1) (c := 1) primality_8759969316349991991931679 (by decide)
  simp

/-- Exact divisor count at offset 2. -/
theorem offset_2 : σ 0 (nearMiss - 2) = 4 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 4379984658174995995965839) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 4379984658174995995965839) (e := 1) (m := 1) (c := 1) primality_4379984658174995995965839 (by decide)
  simp

/-- Exact divisor count at offset 3. -/
theorem offset_3 : σ 0 (nearMiss - 3) = 4 := by
  apply count_prime_power_mul (p := 3) (e := 1) (m := 2919989772116663997310559) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 2919989772116663997310559) (e := 1) (m := 1) (c := 1) primality_2919989772116663997310559 (by decide)
  simp

/-- Exact divisor count at offset 4. -/
theorem offset_4 : σ 0 (nearMiss - 4) = 6 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 2189992329087497997982919) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 2189992329087497997982919) (e := 1) (m := 1) (c := 1) primality_2189992329087497997982919 (by decide)
  simp

/-- Exact divisor count at offset 5. -/
theorem offset_5 : σ 0 (nearMiss - 5) = 6 := by
  apply count_prime_power_mul (p := 5) (e := 2) (m := 350398772653999679677267) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 350398772653999679677267) (e := 1) (m := 1) (c := 1) primality_350398772653999679677267 (by decide)
  simp

/-- Exact divisor count at offset 6. -/
theorem offset_6 : σ 0 (nearMiss - 6) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 4379984658174995995965837) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 1459994886058331998655279) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 1459994886058331998655279) (e := 1) (m := 1) (c := 1) primality_1459994886058331998655279 (by decide)
  simp

/-- Exact divisor count at offset 7. -/
theorem offset_7 : σ 0 (nearMiss - 7) = 4 := by
  apply count_prime_power_mul (p := 7) (e := 1) (m := 1251424188049998855990239) (c := 2) primality_7 (by decide)
  apply count_prime_power_mul (p := 1251424188049998855990239) (e := 1) (m := 1) (c := 1) primality_1251424188049998855990239 (by decide)
  simp

/-- Exact divisor count at offset 8. -/
theorem offset_8 : σ 0 (nearMiss - 8) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 3) (m := 1094996164543748998991459) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 1094996164543748998991459) (e := 1) (m := 1) (c := 1) primality_1094996164543748998991459 (by decide)
  simp

/-- Exact divisor count at offset 9. -/
theorem offset_9 : σ 0 (nearMiss - 9) = 6 := by
  apply count_prime_power_mul (p := 3) (e := 2) (m := 973329924038887999103519) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 973329924038887999103519) (e := 1) (m := 1) (c := 1) primality_973329924038887999103519 (by decide)
  simp

/-- Exact divisor count at offset 10. -/
theorem offset_10 : σ 0 (nearMiss - 10) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 4379984658174995995965835) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 5) (e := 1) (m := 875996931634999199193167) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 875996931634999199193167) (e := 1) (m := 1) (c := 1) primality_875996931634999199193167 (by decide)
  simp

/-- Exact divisor count at offset 11. -/
theorem offset_11 : σ 0 (nearMiss - 11) = 4 := by
  apply count_prime_power_mul (p := 11) (e := 1) (m := 796360846940908362902879) (c := 2) primality_11 (by decide)
  apply count_prime_power_mul (p := 796360846940908362902879) (e := 1) (m := 1) (c := 1) primality_796360846940908362902879 (by decide)
  simp

/-- Exact divisor count at offset 12. -/
theorem offset_12 : σ 0 (nearMiss - 12) = 12 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 2189992329087497997982917) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 729997443029165999327639) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 729997443029165999327639) (e := 1) (m := 1) (c := 1) primality_729997443029165999327639 (by decide)
  simp

/-- Exact divisor count at offset 13. -/
theorem offset_13 : σ 0 (nearMiss - 13) = 16 := by
  apply count_prime_power_mul (p := 13) (e := 1) (m := 673843793565383999379359) (c := 8) primality_13 (by decide)
  apply count_prime_power_mul (p := 17) (e := 1) (m := 39637870209728470551727) (c := 4) primality_17 (by decide)
  apply count_prime_power_mul (p := 15026911) (e := 1) (m := 2637792305399857) (c := 2) primality_15026911 (by decide)
  apply count_prime_power_mul (p := 2637792305399857) (e := 1) (m := 1) (c := 1) primality_2637792305399857 (by decide)
  simp

/-- The first 12 positive shifts meet the canonical budget. -/
theorem twelve_pass : ∀ k : ℕ, 1 ≤ k → k < 13 → σ 0 (nearMiss - k) ≤ k+2 := by
  intro k lo hi
  interval_cases k
  · rw [offset_1]
    decide
  · rw [offset_2]
  · rw [offset_3]
    decide
  · rw [offset_4]
  · rw [offset_5]
    decide
  · rw [offset_6]
  · rw [offset_7]
    decide
  · rw [offset_8]
    decide
  · rw [offset_9]
    decide
  · rw [offset_10]
    decide
  · rw [offset_11]
    decide
  · rw [offset_12]
    decide

/-- Shift 13 is the first strict divisor-budget failure at this endpoint. -/
theorem first_failure_at_thirteen :
    (∀ k : ℕ, 1 ≤ k → k < 13 → σ 0 (nearMiss-k) ≤ k+2) ∧
    13+2 < σ 0 (nearMiss-13) := by
  refine ⟨twelve_pass, ?_⟩
  rw [offset_13]
  decide

#print axioms W49.Erdos647TwelvePass.offset_13
#print axioms W49.Erdos647TwelvePass.twelve_pass
#print axioms W49.Erdos647TwelvePass.first_failure_at_thirteen
end W49.Erdos647TwelvePass
