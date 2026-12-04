import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! A concrete endpoint for Erdős 647 passing the first ten tests.
The primality certificates below exhibit an element of full order modulo each
large prime. All modular powers are reduced using proofs of binary modular
exponentiation. The divisor counts follow from multiplicativity on coprime
prime powers. -/

open ArithmeticFunction.sigma

namespace W49.Erdos647TenPass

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

private theorem primality_29 : Nat.Prime 29 := by
  norm_num

private theorem primality_37 : Nat.Prime 37 := by
  norm_num

private theorem primality_41 : Nat.Prime 41 := by
  norm_num

private theorem primality_47 : Nat.Prime 47 := by
  norm_num

private theorem primality_53 : Nat.Prime 53 := by
  norm_num

private theorem primality_67 : Nat.Prime 67 := by
  norm_num

private theorem primality_89 : Nat.Prime 89 := by
  norm_num

private theorem primality_97 : Nat.Prime 97 := by
  norm_num

private theorem primality_103 : Nat.Prime 103 := by
  norm_num

private theorem primality_127 : Nat.Prime 127 := by
  norm_num

private theorem primality_151 : Nat.Prime 151 := by
  norm_num

private theorem primality_163 : Nat.Prime 163 := by
  norm_num

private theorem primality_179 : Nat.Prime 179 := by
  norm_num

private theorem primality_229 : Nat.Prime 229 := by
  norm_num

private theorem primality_419 : Nat.Prime 419 := by
  norm_num

private theorem primality_1031 : Nat.Prime 1031 := by
  norm_num

private theorem primality_1453 : Nat.Prime 1453 := by
  norm_num

private theorem primality_2011 : Nat.Prime 2011 := by
  norm_num

private theorem primality_2377 : Nat.Prime 2377 := by
  norm_num

private theorem primality_4241 : Nat.Prime 4241 := by
  norm_num

private theorem primality_4363 : Nat.Prime 4363 := by
  norm_num

private theorem primality_4871 : Nat.Prime 4871 := by
  norm_num

private theorem primality_7333 : Nat.Prime 7333 := by
  norm_num

private theorem primality_9803 : Nat.Prime 9803 := by
  norm_num

private theorem primality_12893 : Nat.Prime 12893 := by
  norm_num

private theorem primality_13421 : Nat.Prime 13421 := by
  norm_num

private theorem primality_37633 : Nat.Prime 37633 := by
  apply prime_of_witness (a := (5 : ZMod 37633))
  · change (5 : ZMod 37633) ^ 37632 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 147) 8 primality_2 ?_ ?_
    · change (5 : ZMod 37633) ^ 18816 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 49) 1 primality_3 ?_ ?_
    · change (5 : ZMod 37633) ^ 12544 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 1) 2 primality_7 ?_ ?_
    · change (5 : ZMod 37633) ^ 5376 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_45343 : Nat.Prime 45343 := by
  apply prime_of_witness (a := (6 : ZMod 45343))
  · change (6 : ZMod 45343) ^ 45342 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 22671) 1 primality_2 ?_ ?_
    · change (6 : ZMod 45343) ^ 22671 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 2519) 2 primality_3 ?_ ?_
    · change (6 : ZMod 45343) ^ 15114 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 229) 1 primality_11 ?_ ?_
    · change (6 : ZMod 45343) ^ 4122 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 229) (rest := 1) 1 primality_229 ?_ ?_
    · change (6 : ZMod 45343) ^ 198 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_80527 : Nat.Prime 80527 := by
  apply prime_of_witness (a := (3 : ZMod 80527))
  · change (3 : ZMod 80527) ^ 80526 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 40263) 1 primality_2 ?_ ?_
    · change (3 : ZMod 80527) ^ 40263 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 13421) 1 primality_3 ?_ ?_
    · change (3 : ZMod 80527) ^ 26842 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13421) (rest := 1) 1 primality_13421 ?_ ?_
    · change (3 : ZMod 80527) ^ 6 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_85619 : Nat.Prime 85619 := by
  apply prime_of_witness (a := (6 : ZMod 85619))
  · change (6 : ZMod 85619) ^ 85618 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 42809) 1 primality_2 ?_ ?_
    · change (6 : ZMod 85619) ^ 42809 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 3293) 1 primality_13 ?_ ?_
    · change (6 : ZMod 85619) ^ 6586 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 37) (rest := 89) 1 primality_37 ?_ ?_
    · change (6 : ZMod 85619) ^ 2314 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 89) (rest := 1) 1 primality_89 ?_ ?_
    · change (6 : ZMod 85619) ^ 962 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_181457 : Nat.Prime 181457 := by
  apply prime_of_witness (a := (3 : ZMod 181457))
  · change (3 : ZMod 181457) ^ 181456 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 11341) 4 primality_2 ?_ ?_
    · change (3 : ZMod 181457) ^ 90728 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 1031) 1 primality_11 ?_ ?_
    · change (3 : ZMod 181457) ^ 16496 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1031) (rest := 1) 1 primality_1031 ?_ ?_
    · change (3 : ZMod 181457) ^ 176 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_204583 : Nat.Prime 204583 := by
  apply prime_of_witness (a := (11 : ZMod 204583))
  · change (11 : ZMod 204583) ^ 204582 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 102291) 1 primality_2 ?_ ?_
    · change (11 : ZMod 204583) ^ 102291 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 34097) 1 primality_3 ?_ ?_
    · change (11 : ZMod 204583) ^ 68194 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 4871) 1 primality_7 ?_ ?_
    · change (11 : ZMod 204583) ^ 29226 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4871) (rest := 1) 1 primality_4871 ?_ ?_
    · change (11 : ZMod 204583) ^ 42 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_318137 : Nat.Prime 318137 := by
  apply prime_of_witness (a := (3 : ZMod 318137))
  · change (3 : ZMod 318137) ^ 318136 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 39767) 3 primality_2 ?_ ?_
    · change (3 : ZMod 318137) ^ 159068 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 5681) 1 primality_7 ?_ ?_
    · change (3 : ZMod 318137) ^ 45448 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 437) 1 primality_13 ?_ ?_
    · change (3 : ZMod 318137) ^ 24472 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 23) 1 primality_19 ?_ ?_
    · change (3 : ZMod 318137) ^ 16744 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 23) (rest := 1) 1 primality_23 ?_ ?_
    · change (3 : ZMod 318137) ^ 13832 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_357767 : Nat.Prime 357767 := by
  apply prime_of_witness (a := (5 : ZMod 357767))
  · change (5 : ZMod 357767) ^ 357766 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 178883) 1 primality_2 ?_ ?_
    · change (5 : ZMod 357767) ^ 178883 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 41) (rest := 4363) 1 primality_41 ?_ ?_
    · change (5 : ZMod 357767) ^ 8726 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4363) (rest := 1) 1 primality_4363 ?_ ?_
    · change (5 : ZMod 357767) ^ 82 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_533989 : Nat.Prime 533989 := by
  apply prime_of_witness (a := (6 : ZMod 533989))
  · change (6 : ZMod 533989) ^ 533988 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 133497) 2 primality_2 ?_ ?_
    · change (6 : ZMod 533989) ^ 266994 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 14833) 2 primality_3 ?_ ?_
    · change (6 : ZMod 533989) ^ 177996 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 2119) 1 primality_7 ?_ ?_
    · change (6 : ZMod 533989) ^ 76284 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 163) 1 primality_13 ?_ ?_
    · change (6 : ZMod 533989) ^ 41076 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 163) (rest := 1) 1 primality_163 ?_ ?_
    · change (6 : ZMod 533989) ^ 3276 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_4354969 : Nat.Prime 4354969 := by
  apply prime_of_witness (a := (7 : ZMod 4354969))
  · change (7 : ZMod 4354969) ^ 4354968 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 544371) 3 primality_2 ?_ ?_
    · change (7 : ZMod 4354969) ^ 2177484 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 181457) 1 primality_3 ?_ ?_
    · change (7 : ZMod 4354969) ^ 1451656 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 181457) (rest := 1) 1 primality_181457 ?_ ?_
    · change (7 : ZMod 4354969) ^ 24 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_5169103 : Nat.Prime 5169103 := by
  apply prime_of_witness (a := (3 : ZMod 5169103))
  · change (3 : ZMod 5169103) ^ 5169102 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2584551) 1 primality_2 ?_ ?_
    · change (3 : ZMod 5169103) ^ 2584551 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 861517) 1 primality_3 ?_ ?_
    · change (3 : ZMod 5169103) ^ 1723034 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 45343) 1 primality_19 ?_ ?_
    · change (3 : ZMod 5169103) ^ 272058 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 45343) (rest := 1) 1 primality_45343 ?_ ?_
    · change (3 : ZMod 5169103) ^ 114 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_7191997 : Nat.Prime 7191997 := by
  apply prime_of_witness (a := (5 : ZMod 7191997))
  · change (5 : ZMod 7191997) ^ 7191996 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1797999) 2 primality_2 ?_ ?_
    · change (5 : ZMod 7191997) ^ 3595998 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 599333) 1 primality_3 ?_ ?_
    · change (5 : ZMod 7191997) ^ 2397332 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 85619) 1 primality_7 ?_ ?_
    · change (5 : ZMod 7191997) ^ 1027428 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 85619) (rest := 1) 1 primality_85619 ?_ ?_
    · change (5 : ZMod 7191997) ^ 84 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_134157983 : Nat.Prime 134157983 := by
  apply prime_of_witness (a := (5 : ZMod 134157983))
  · change (5 : ZMod 134157983) ^ 134157982 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 67078991) 1 primality_2 ?_ ?_
    · change (5 : ZMod 134157983) ^ 67078991 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 1368959) 2 primality_7 ?_ ?_
    · change (5 : ZMod 134157983) ^ 19165426 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 80527) 1 primality_17 ?_ ?_
    · change (5 : ZMod 134157983) ^ 7891646 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 80527) (rest := 1) 1 primality_80527 ?_ ?_
    · change (5 : ZMod 134157983) ^ 1666 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_318375181 : Nat.Prime 318375181 := by
  apply prime_of_witness (a := (6 : ZMod 318375181))
  · change (6 : ZMod 318375181) ^ 318375180 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 79593795) 2 primality_2 ?_ ?_
    · change (6 : ZMod 318375181) ^ 159187590 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 8843755) 2 primality_3 ?_ ?_
    · change (6 : ZMod 318375181) ^ 106125060 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 1768751) 1 primality_5 ?_ ?_
    · change (6 : ZMod 318375181) ^ 63675036 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 47) (rest := 37633) 1 primality_47 ?_ ?_
    · change (6 : ZMod 318375181) ^ 6773940 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 37633) (rest := 1) 1 primality_37633 ?_ ?_
    · change (6 : ZMod 318375181) ^ 8460 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_5094002897 : Nat.Prime 5094002897 := by
  apply prime_of_witness (a := (3 : ZMod 5094002897))
  · change (3 : ZMod 5094002897) ^ 5094002896 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 318375181) 4 primality_2 ?_ ?_
    · change (3 : ZMod 5094002897) ^ 2547001448 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 318375181) (rest := 1) 1 primality_318375181 ?_ ?_
    · change (3 : ZMod 5094002897) ^ 16 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_7641382591 : Nat.Prime 7641382591 := by
  apply prime_of_witness (a := (6 : ZMod 7641382591))
  · change (6 : ZMod 7641382591) ^ 7641382590 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3820691295) 1 primality_2 ?_ ?_
    · change (6 : ZMod 7641382591) ^ 3820691295 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 141507085) 3 primality_3 ?_ ?_
    · change (6 : ZMod 7641382591) ^ 2547127530 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 28301417) 1 primality_5 ?_ ?_
    · change (6 : ZMod 7641382591) ^ 1528276518 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 53) (rest := 533989) 1 primality_53 ?_ ?_
    · change (6 : ZMod 7641382591) ^ 144177030 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 533989) (rest := 1) 1 primality_533989 ?_ ?_
    · change (6 : ZMod 7641382591) ^ 14310 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_17977169723 : Nat.Prime 17977169723 := by
  apply prime_of_witness (a := (2 : ZMod 17977169723))
  · change (2 : ZMod 17977169723) ^ 17977169722 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8988584861) 1 primality_2 ?_ ?_
    · change (2 : ZMod 17977169723) ^ 8988584861 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 67) (rest := 134157983) 1 primality_67 ?_ ?_
    · change (2 : ZMod 17977169723) ^ 268315966 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 134157983) (rest := 1) 1 primality_134157983 ?_ ?_
    · change (2 : ZMod 17977169723) ^ 134 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_23808888419 : Nat.Prime 23808888419 := by
  apply prime_of_witness (a := (2 : ZMod 23808888419))
  · change (2 : ZMod 23808888419) ^ 23808888418 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 11904444209) 1 primality_2 ?_ ?_
    · change (2 : ZMod 23808888419) ^ 11904444209 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 242947841) 2 primality_7 ?_ ?_
    · change (2 : ZMod 23808888419) ^ 3401269774 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 47) (rest := 5169103) 1 primality_47 ?_ ?_
    · change (2 : ZMod 23808888419) ^ 506572094 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5169103) (rest := 1) 1 primality_5169103 ?_ ?_
    · change (2 : ZMod 23808888419) ^ 4606 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_45848295547 : Nat.Prime 45848295547 := by
  apply prime_of_witness (a := (3 : ZMod 45848295547))
  · change (3 : ZMod 45848295547) ^ 45848295546 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 22924147773) 1 primality_2 ?_ ?_
    · change (3 : ZMod 45848295547) ^ 22924147773 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 7641382591) 1 primality_3 ?_ ?_
    · change (3 : ZMod 45848295547) ^ 15282765182 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7641382591) (rest := 1) 1 primality_7641382591 ?_ ?_
    · change (3 : ZMod 45848295547) ^ 6 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_13856773059859 : Nat.Prime 13856773059859 := by
  apply prime_of_witness (a := (2 : ZMod 13856773059859))
  · change (2 : ZMod 13856773059859) ^ 13856773059858 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 6928386529929) 1 primality_2 ?_ ?_
    · change (2 : ZMod 13856773059859) ^ 6928386529929 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 2309462176643) 1 primality_3 ?_ ?_
    · change (2 : ZMod 13856773059859) ^ 4618924353286 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 97) (rest := 23808888419) 1 primality_97 ?_ ?_
    · change (2 : ZMod 13856773059859) ^ 142853330514 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 23808888419) (rest := 1) 1 primality_23808888419 ?_ ?_
    · change (2 : ZMod 13856773059859) ^ 582 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_960446927515307 : Nat.Prime 960446927515307 := by
  apply prime_of_witness (a := (5 : ZMod 960446927515307))
  · change (5 : ZMod 960446927515307) ^ 960446927515306 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 480223463757653) 1 primality_2 ?_ ?_
    · change (5 : ZMod 960446927515307) ^ 480223463757653 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 9800478852197) 2 primality_7 ?_ ?_
    · change (5 : ZMod 960446927515307) ^ 137206703930758 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 890952622927) 1 primality_11 ?_ ?_
    · change (5 : ZMod 960446927515307) ^ 87313357046846 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 204583) (rest := 4354969) 1 primality_204583 ?_ ?_
    · change (5 : ZMod 960446927515307) ^ 4694656582 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4354969) (rest := 1) 1 primality_4354969 ?_ ?_
    · change (5 : ZMod 960446927515307) ^ 220540474 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1517147221754383 : Nat.Prime 1517147221754383 := by
  apply prime_of_witness (a := (7 : ZMod 1517147221754383))
  · change (7 : ZMod 1517147221754383) ^ 1517147221754382 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 758573610877191) 1 primality_2 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 758573610877191 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 252857870292397) 1 primality_3 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 505715740584794 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 14873992370141) 1 primality_17 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 89243954220846 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4241) (rest := 3507189901) 1 primality_4241 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 357733369902 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 9803) (rest := 357767) 1 primality_9803 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 154763564394 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 357767) (rest := 1) 1 primality_357767 ?_ ?_
    · change (7 : ZMod 1517147221754383) ^ 4240601346 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1568881576235443 : Nat.Prime 1568881576235443 := by
  apply prime_of_witness (a := (3 : ZMod 1568881576235443))
  · change (3 : ZMod 1568881576235443) ^ 1568881576235442 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 784440788117721) 1 primality_2 ?_ ?_
    · change (3 : ZMod 1568881576235443) ^ 784440788117721 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 261480262705907) 1 primality_3 ?_ ?_
    · change (3 : ZMod 1568881576235443) ^ 522960525411814 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 37354323243701) 1 primality_7 ?_ ?_
    · change (3 : ZMod 1568881576235443) ^ 224125939462206 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7333) (rest := 5094002897) 1 primality_7333 ?_ ?_
    · change (3 : ZMod 1568881576235443) ^ 213948121674 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5094002897) (rest := 1) 1 primality_5094002897 ?_ ?_
    · change (3 : ZMod 1568881576235443) ^ 307986 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_104175219864019963 : Nat.Prime 104175219864019963 := by
  apply prime_of_witness (a := (3 : ZMod 104175219864019963))
  · change (3 : ZMod 104175219864019963) ^ 104175219864019962 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 52087609932009981) 1 primality_2 ?_ ?_
    · change (3 : ZMod 104175219864019963) ^ 52087609932009981 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 17362536644003327) 1 primality_3 ?_ ?_
    · change (3 : ZMod 104175219864019963) ^ 34725073288006654 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 2480362377714761) 1 primality_7 ?_ ?_
    · change (3 : ZMod 104175219864019963) ^ 14882174266288566 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 179) (rest := 13856773059859) 1 primality_179 ?_ ?_
    · change (3 : ZMod 104175219864019963) ^ 581984468514078 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13856773059859) (rest := 1) 1 primality_13856773059859 ?_ ?_
    · change (3 : ZMod 104175219864019963) ^ 7518 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_636965919951589859 : Nat.Prime 636965919951589859 := by
  apply prime_of_witness (a := (2 : ZMod 636965919951589859))
  · change (2 : ZMod 636965919951589859) ^ 636965919951589858 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 318482959975794929) 1 primality_2 ?_ ?_
    · change (2 : ZMod 636965919951589859) ^ 318482959975794929 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 45497565710827847) 1 primality_7 ?_ ?_
    · change (2 : ZMod 636965919951589859) ^ 90995131421655694 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29) (rest := 1568881576235443) 1 primality_29 ?_ ?_
    · change (2 : ZMod 636965919951589859) ^ 21964342067296202 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1568881576235443) (rest := 1) 1 primality_1568881576235443 ?_ ?_
    · change (2 : ZMod 636965919951589859) ^ 406 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1386577195154999363 : Nat.Prime 1386577195154999363 := by
  apply prime_of_witness (a := (2 : ZMod 1386577195154999363))
  · change (2 : ZMod 1386577195154999363) ^ 1386577195154999362 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 693288597577499681) 1 primality_2 ?_ ?_
    · change (2 : ZMod 1386577195154999363) ^ 693288597577499681 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 127) (rest := 5458965335255903) 1 primality_127 ?_ ?_
    · change (2 : ZMod 1386577195154999363) ^ 10917930670511806 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 151) (rest := 36152088312953) 1 primality_151 ?_ ?_
    · change (2 : ZMod 1386577195154999363) ^ 9182630431490062 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2011) (rest := 17977169723) 1 primality_2011 ?_ ?_
    · change (2 : ZMod 1386577195154999363) ^ 689496367555942 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17977169723) (rest := 1) 1 primality_17977169723 ?_ ?_
    · change (2 : ZMod 1386577195154999363) ^ 77129894 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_32235146632963425191 : Nat.Prime 32235146632963425191 := by
  apply prime_of_witness (a := (43 : ZMod 32235146632963425191))
  · change (43 : ZMod 32235146632963425191) ^ 32235146632963425190 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 16117573316481712595) 1 primality_2 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 16117573316481712595 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 3223514663296342519) 1 primality_5 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 6447029326592685038 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 247962666407410963) 1 primality_13 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 2479626664074109630 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 14586039200435939) 1 primality_17 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 1896185096056672070 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 318137) (rest := 45848295547) 1 primality_318137 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 101324733158870 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 45848295547) (rest := 1) 1 primality_45848295547 ?_ ?_
    · change (43 : ZMod 32235146632963425191) ^ 703082770 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_967054398988902755731 : Nat.Prime 967054398988902755731 := by
  apply prime_of_witness (a := (3 : ZMod 967054398988902755731))
  · change (3 : ZMod 967054398988902755731) ^ 967054398988902755730 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 483527199494451377865) 1 primality_2 ?_ ?_
    · change (3 : ZMod 967054398988902755731) ^ 483527199494451377865 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 161175733164817125955) 1 primality_3 ?_ ?_
    · change (3 : ZMod 967054398988902755731) ^ 322351466329634251910 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 32235146632963425191) 1 primality_5 ?_ ?_
    · change (3 : ZMod 967054398988902755731) ^ 193410879797780551146 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 32235146632963425191) (rest := 1) 1 primality_32235146632963425191 ?_ ?_
    · change (3 : ZMod 967054398988902755731) ^ 30 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2686262219413618765919 : Nat.Prime 2686262219413618765919 := by
  apply prime_of_witness (a := (17 : ZMod 2686262219413618765919))
  · change (17 : ZMod 2686262219413618765919) ^ 2686262219413618765918 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1343131109706809382959) 1 primality_2 ?_ ?_
    · change (17 : ZMod 2686262219413618765919) ^ 1343131109706809382959 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 12893) (rest := 104175219864019963) 1 primality_12893 ?_ ?_
    · change (17 : ZMod 2686262219413618765919) ^ 208350439728039926 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 104175219864019963) (rest := 1) 1 primality_104175219864019963 ?_ ?_
    · change (17 : ZMod 2686262219413618765919) ^ 25786 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_3022044996840321111659 : Nat.Prime 3022044996840321111659 := by
  apply prime_of_witness (a := (2 : ZMod 3022044996840321111659))
  · change (2 : ZMod 3022044996840321111659) ^ 3022044996840321111658 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1511022498420160555829) 1 primality_2 ?_ ?_
    · change (2 : ZMod 3022044996840321111659) ^ 1511022498420160555829 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 419) (rest := 3606258946110168391) 1 primality_419 ?_ ?_
    · change (2 : ZMod 3022044996840321111659) ^ 7212517892220336782 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2377) (rest := 1517147221754383) 1 primality_2377 ?_ ?_
    · change (2 : ZMod 3022044996840321111659) ^ 1271369371830172954 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1517147221754383) (rest := 1) 1 primality_1517147221754383 ?_ ?_
    · change (2 : ZMod 3022044996840321111659) ^ 1991926 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_4029393329120428148879 : Nat.Prime 4029393329120428148879 := by
  apply prime_of_witness (a := (17 : ZMod 4029393329120428148879))
  · change (17 : ZMod 4029393329120428148879) ^ 4029393329120428148878 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2014696664560214074439) 1 primality_2 ?_ ?_
    · change (17 : ZMod 4029393329120428148879) ^ 2014696664560214074439 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1453) (rest := 1386577195154999363) 1 primality_1453 ?_ ?_
    · change (17 : ZMod 4029393329120428148879) ^ 2773154390309998726 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1386577195154999363) (rest := 1) 1 primality_1386577195154999363 ?_ ?_
    · change (17 : ZMod 4029393329120428148879) ^ 2906 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_5372524438827237531839 : Nat.Prime 5372524438827237531839 := by
  apply prime_of_witness (a := (41 : ZMod 5372524438827237531839))
  · change (41 : ZMod 5372524438827237531839) ^ 5372524438827237531838 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2686262219413618765919) 1 primality_2 ?_ ?_
    · change (41 : ZMod 5372524438827237531839) ^ 2686262219413618765919 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2686262219413618765919) (rest := 1) 1 primality_2686262219413618765919 ?_ ?_
    · change (41 : ZMod 5372524438827237531839) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_6044089993680642223319 : Nat.Prime 6044089993680642223319 := by
  apply prime_of_witness (a := (17 : ZMod 6044089993680642223319))
  · change (17 : ZMod 6044089993680642223319) ^ 6044089993680642223318 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3022044996840321111659) 1 primality_2 ?_ ?_
    · change (17 : ZMod 6044089993680642223319) ^ 3022044996840321111659 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3022044996840321111659) (rest := 1) 1 primality_3022044996840321111659 ?_ ?_
    · change (17 : ZMod 6044089993680642223319) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_8058786658240856297759 : Nat.Prime 8058786658240856297759 := by
  apply prime_of_witness (a := (41 : ZMod 8058786658240856297759))
  · change (41 : ZMod 8058786658240856297759) ^ 8058786658240856297758 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4029393329120428148879) 1 primality_2 ?_ ?_
    · change (41 : ZMod 8058786658240856297759) ^ 4029393329120428148879 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4029393329120428148879) (rest := 1) 1 primality_4029393329120428148879 ?_ ?_
    · change (41 : ZMod 8058786658240856297759) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_9670543989889027557311 : Nat.Prime 9670543989889027557311 := by
  apply prime_of_witness (a := (17 : ZMod 9670543989889027557311))
  · change (17 : ZMod 9670543989889027557311) ^ 9670543989889027557310 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4835271994944513778655) 1 primality_2 ?_ ?_
    · change (17 : ZMod 9670543989889027557311) ^ 4835271994944513778655 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 967054398988902755731) 1 primality_5 ?_ ?_
    · change (17 : ZMod 9670543989889027557311) ^ 1934108797977805511462 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 967054398988902755731) (rest := 1) 1 primality_967054398988902755731 ?_ ?_
    · change (17 : ZMod 9670543989889027557311) ^ 10 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_12088179987361284446639 : Nat.Prime 12088179987361284446639 := by
  apply prime_of_witness (a := (41 : ZMod 12088179987361284446639))
  · change (41 : ZMod 12088179987361284446639) ^ 12088179987361284446638 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 6044089993680642223319) 1 primality_2 ?_ ?_
    · change (41 : ZMod 12088179987361284446639) ^ 6044089993680642223319 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6044089993680642223319) (rest := 1) 1 primality_6044089993680642223319 ?_ ?_
    · change (41 : ZMod 12088179987361284446639) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_16117573316481712595519 : Nat.Prime 16117573316481712595519 := by
  apply prime_of_witness (a := (41 : ZMod 16117573316481712595519))
  · change (41 : ZMod 16117573316481712595519) ^ 16117573316481712595518 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8058786658240856297759) 1 primality_2 ?_ ?_
    · change (41 : ZMod 16117573316481712595519) ^ 8058786658240856297759 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 8058786658240856297759) (rest := 1) 1 primality_8058786658240856297759 ?_ ?_
    · change (41 : ZMod 16117573316481712595519) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_24176359974722568893279 : Nat.Prime 24176359974722568893279 := by
  apply prime_of_witness (a := (17 : ZMod 24176359974722568893279))
  · change (17 : ZMod 24176359974722568893279) ^ 24176359974722568893278 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 12088179987361284446639) 1 primality_2 ?_ ?_
    · change (17 : ZMod 24176359974722568893279) ^ 12088179987361284446639 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 12088179987361284446639) (rest := 1) 1 primality_12088179987361284446639 ?_ ?_
    · change (17 : ZMod 24176359974722568893279) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_48352719949445137786559 : Nat.Prime 48352719949445137786559 := by
  apply prime_of_witness (a := (17 : ZMod 48352719949445137786559))
  · change (17 : ZMod 48352719949445137786559) ^ 48352719949445137786558 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 24176359974722568893279) 1 primality_2 ?_ ?_
    · change (17 : ZMod 48352719949445137786559) ^ 24176359974722568893279 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 24176359974722568893279) (rest := 1) 1 primality_24176359974722568893279 ?_ ?_
    · change (17 : ZMod 48352719949445137786559) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem count_prime_power_mul {p e m c : ℕ} (hp : p.Prime)
    (hm : (p ^ e).Coprime m) (hc : σ 0 m = c) :
    σ 0 (p ^ e * m) = (e + 1) * c := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, hc]

/-- The endpoint with ten successful predecessor tests. -/
abbrev nearMiss : ℕ := 48352719949445137786560

/-- Exact divisor count at offset 1. -/
theorem offset_1 : σ 0 (nearMiss - 1) = 2 := by
  apply count_prime_power_mul (p := 48352719949445137786559) (e := 1) (m := 1) (c := 1) primality_48352719949445137786559 (by decide)
  simp

/-- Exact divisor count at offset 2. -/
theorem offset_2 : σ 0 (nearMiss - 2) = 4 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 24176359974722568893279) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 24176359974722568893279) (e := 1) (m := 1) (c := 1) primality_24176359974722568893279 (by decide)
  simp

/-- Exact divisor count at offset 3. -/
theorem offset_3 : σ 0 (nearMiss - 3) = 4 := by
  apply count_prime_power_mul (p := 3) (e := 1) (m := 16117573316481712595519) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 16117573316481712595519) (e := 1) (m := 1) (c := 1) primality_16117573316481712595519 (by decide)
  simp

/-- Exact divisor count at offset 4. -/
theorem offset_4 : σ 0 (nearMiss - 4) = 6 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 12088179987361284446639) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 12088179987361284446639) (e := 1) (m := 1) (c := 1) primality_12088179987361284446639 (by decide)
  simp

/-- Exact divisor count at offset 5. -/
theorem offset_5 : σ 0 (nearMiss - 5) = 4 := by
  apply count_prime_power_mul (p := 5) (e := 1) (m := 9670543989889027557311) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 9670543989889027557311) (e := 1) (m := 1) (c := 1) primality_9670543989889027557311 (by decide)
  simp

/-- Exact divisor count at offset 6. -/
theorem offset_6 : σ 0 (nearMiss - 6) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 24176359974722568893277) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 8058786658240856297759) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 8058786658240856297759) (e := 1) (m := 1) (c := 1) primality_8058786658240856297759 (by decide)
  simp

/-- Exact divisor count at offset 7. -/
theorem offset_7 : σ 0 (nearMiss - 7) = 8 := by
  apply count_prime_power_mul (p := 7) (e := 1) (m := 6907531421349305398079) (c := 4) primality_7 (by decide)
  apply count_prime_power_mul (p := 7191997) (e := 1) (m := 960446927515307) (c := 2) primality_7191997 (by decide)
  apply count_prime_power_mul (p := 960446927515307) (e := 1) (m := 1) (c := 1) primality_960446927515307 (by decide)
  simp

/-- Exact divisor count at offset 8. -/
theorem offset_8 : σ 0 (nearMiss - 8) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 3) (m := 6044089993680642223319) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 6044089993680642223319) (e := 1) (m := 1) (c := 1) primality_6044089993680642223319 (by decide)
  simp

/-- Exact divisor count at offset 9. -/
theorem offset_9 : σ 0 (nearMiss - 9) = 6 := by
  apply count_prime_power_mul (p := 3) (e := 2) (m := 5372524438827237531839) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 5372524438827237531839) (e := 1) (m := 1) (c := 1) primality_5372524438827237531839 (by decide)
  simp

/-- Exact divisor count at offset 10. -/
theorem offset_10 : σ 0 (nearMiss - 10) = 12 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 24176359974722568893275) (c := 6) primality_2 (by decide)
  apply count_prime_power_mul (p := 5) (e := 2) (m := 967054398988902755731) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 967054398988902755731) (e := 1) (m := 1) (c := 1) primality_967054398988902755731 (by decide)
  simp

/-- Exact divisor count at offset 11. -/
theorem offset_11 : σ 0 (nearMiss - 11) = 16 := by
  apply count_prime_power_mul (p := 11) (e := 1) (m := 4395701813585921616959) (c := 8) primality_11 (by decide)
  apply count_prime_power_mul (p := 67) (e := 1) (m := 65607489755013755477) (c := 4) primality_67 (by decide)
  apply count_prime_power_mul (p := 103) (e := 1) (m := 636965919951589859) (c := 2) primality_103 (by decide)
  apply count_prime_power_mul (p := 636965919951589859) (e := 1) (m := 1) (c := 1) primality_636965919951589859 (by decide)
  simp

/-- Each of the first ten positive shifts meets the canonical budget. -/
theorem ten_pass : ∀ k : ℕ, 1 ≤ k → k < 11 → σ 0 (nearMiss - k) ≤ k+2 := by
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

/-- Shift eleven is the first strict divisor-budget failure at this endpoint. -/
theorem first_failure_at_eleven :
    (∀ k : ℕ, 1 ≤ k → k < 11 → σ 0 (nearMiss-k) ≤ k+2) ∧
    11+2 < σ 0 (nearMiss-11) := by
  refine ⟨ten_pass, ?_⟩
  rw [offset_11]
  decide

#print axioms W49.Erdos647TenPass.offset_11
#print axioms W49.Erdos647TenPass.ten_pass
#print axioms W49.Erdos647TenPass.first_failure_at_eleven
end W49.Erdos647TenPass
