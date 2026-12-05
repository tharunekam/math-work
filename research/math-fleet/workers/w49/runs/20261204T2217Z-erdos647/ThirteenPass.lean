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

namespace W49.Erdos647ThirteenPass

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

private theorem primality_29 : Nat.Prime 29 := by
  norm_num

private theorem primality_41 : Nat.Prime 41 := by
  norm_num

private theorem primality_43 : Nat.Prime 43 := by
  norm_num

private theorem primality_53 : Nat.Prime 53 := by
  norm_num

private theorem primality_61 : Nat.Prime 61 := by
  norm_num

private theorem primality_71 : Nat.Prime 71 := by
  norm_num

private theorem primality_89 : Nat.Prime 89 := by
  norm_num

private theorem primality_97 : Nat.Prime 97 := by
  norm_num

private theorem primality_101 : Nat.Prime 101 := by
  norm_num

private theorem primality_167 : Nat.Prime 167 := by
  norm_num

private theorem primality_211 : Nat.Prime 211 := by
  norm_num

private theorem primality_229 : Nat.Prime 229 := by
  norm_num

private theorem primality_251 : Nat.Prime 251 := by
  norm_num

private theorem primality_269 : Nat.Prime 269 := by
  norm_num

private theorem primality_317 : Nat.Prime 317 := by
  norm_num

private theorem primality_461 : Nat.Prime 461 := by
  norm_num

private theorem primality_487 : Nat.Prime 487 := by
  norm_num

private theorem primality_727 : Nat.Prime 727 := by
  norm_num

private theorem primality_1151 : Nat.Prime 1151 := by
  norm_num

private theorem primality_1217 : Nat.Prime 1217 := by
  norm_num

private theorem primality_1229 : Nat.Prime 1229 := by
  norm_num

private theorem primality_1399 : Nat.Prime 1399 := by
  norm_num

private theorem primality_1699 : Nat.Prime 1699 := by
  norm_num

private theorem primality_2243 : Nat.Prime 2243 := by
  norm_num

private theorem primality_2339 : Nat.Prime 2339 := by
  norm_num

private theorem primality_2381 : Nat.Prime 2381 := by
  norm_num

private theorem primality_2707 : Nat.Prime 2707 := by
  norm_num

private theorem primality_2741 : Nat.Prime 2741 := by
  norm_num

private theorem primality_3163 : Nat.Prime 3163 := by
  norm_num

private theorem primality_3457 : Nat.Prime 3457 := by
  norm_num

private theorem primality_4289 : Nat.Prime 4289 := by
  norm_num

private theorem primality_6133 : Nat.Prime 6133 := by
  norm_num

private theorem primality_7873 : Nat.Prime 7873 := by
  norm_num

private theorem primality_10211 : Nat.Prime 10211 := by
  norm_num

private theorem primality_10847 : Nat.Prime 10847 := by
  norm_num

private theorem primality_14281 : Nat.Prime 14281 := by
  norm_num

private theorem primality_22123 : Nat.Prime 22123 := by
  apply prime_of_witness (a := (2 : ZMod 22123))
  · change (2 : ZMod 22123) ^ 22122 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 11061) 1 primality_2 ?_ ?_
    · change (2 : ZMod 22123) ^ 11061 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 1229) 2 primality_3 ?_ ?_
    · change (2 : ZMod 22123) ^ 7374 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1229) (rest := 1) 1 primality_1229 ?_ ?_
    · change (2 : ZMod 22123) ^ 18 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_22877 : Nat.Prime 22877 := by
  apply prime_of_witness (a := (2 : ZMod 22877))
  · change (2 : ZMod 22877) ^ 22876 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 5719) 2 primality_2 ?_ ?_
    · change (2 : ZMod 22877) ^ 11438 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 817) 1 primality_7 ?_ ?_
    · change (2 : ZMod 22877) ^ 3268 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 43) 1 primality_19 ?_ ?_
    · change (2 : ZMod 22877) ^ 1204 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43) (rest := 1) 1 primality_43 ?_ ?_
    · change (2 : ZMod 22877) ^ 532 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_29209 : Nat.Prime 29209 := by
  apply prime_of_witness (a := (7 : ZMod 29209))
  · change (7 : ZMod 29209) ^ 29208 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3651) 3 primality_2 ?_ ?_
    · change (7 : ZMod 29209) ^ 14604 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 1217) 1 primality_3 ?_ ?_
    · change (7 : ZMod 29209) ^ 9736 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1217) (rest := 1) 1 primality_1217 ?_ ?_
    · change (7 : ZMod 29209) ^ 24 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_36871 : Nat.Prime 36871 := by
  apply prime_of_witness (a := (15 : ZMod 36871))
  · change (15 : ZMod 36871) ^ 36870 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 18435) 1 primality_2 ?_ ?_
    · change (15 : ZMod 36871) ^ 18435 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 6145) 1 primality_3 ?_ ?_
    · change (15 : ZMod 36871) ^ 12290 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 1229) 1 primality_5 ?_ ?_
    · change (15 : ZMod 36871) ^ 7374 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1229) (rest := 1) 1 primality_1229 ?_ ?_
    · change (15 : ZMod 36871) ^ 30 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_54979 : Nat.Prime 54979 := by
  apply prime_of_witness (a := (3 : ZMod 54979))
  · change (3 : ZMod 54979) ^ 54978 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 27489) 1 primality_2 ?_ ?_
    · change (3 : ZMod 54979) ^ 27489 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 9163) 1 primality_3 ?_ ?_
    · change (3 : ZMod 54979) ^ 18326 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 187) 2 primality_7 ?_ ?_
    · change (3 : ZMod 54979) ^ 7854 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 17) 1 primality_11 ?_ ?_
    · change (3 : ZMod 54979) ^ 4998 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 1) 1 primality_17 ?_ ?_
    · change (3 : ZMod 54979) ^ 3234 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_61331 : Nat.Prime 61331 := by
  apply prime_of_witness (a := (2 : ZMod 61331))
  · change (2 : ZMod 61331) ^ 61330 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 30665) 1 primality_2 ?_ ?_
    · change (2 : ZMod 61331) ^ 30665 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 6133) 1 primality_5 ?_ ?_
    · change (2 : ZMod 61331) ^ 12266 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6133) (rest := 1) 1 primality_6133 ?_ ?_
    · change (2 : ZMod 61331) ^ 10 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_67153 : Nat.Prime 67153 := by
  apply prime_of_witness (a := (5 : ZMod 67153))
  · change (5 : ZMod 67153) ^ 67152 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4197) 4 primality_2 ?_ ?_
    · change (5 : ZMod 67153) ^ 33576 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 1399) 1 primality_3 ?_ ?_
    · change (5 : ZMod 67153) ^ 22384 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1399) (rest := 1) 1 primality_1399 ?_ ?_
    · change (5 : ZMod 67153) ^ 48 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_94477 : Nat.Prime 94477 := by
  apply prime_of_witness (a := (2 : ZMod 94477))
  · change (2 : ZMod 94477) ^ 94476 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 23619) 2 primality_2 ?_ ?_
    · change (2 : ZMod 94477) ^ 47238 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 7873) 1 primality_3 ?_ ?_
    · change (2 : ZMod 94477) ^ 31492 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7873) (rest := 1) 1 primality_7873 ?_ ?_
    · change (2 : ZMod 94477) ^ 12 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_115123 : Nat.Prime 115123 := by
  apply prime_of_witness (a := (5 : ZMod 115123))
  · change (5 : ZMod 115123) ^ 115122 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 57561) 1 primality_2 ?_ ?_
    · change (5 : ZMod 115123) ^ 57561 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 19187) 1 primality_3 ?_ ?_
    · change (5 : ZMod 115123) ^ 38374 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 2741) 1 primality_7 ?_ ?_
    · change (5 : ZMod 115123) ^ 16446 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2741) (rest := 1) 1 primality_2741 ?_ ?_
    · change (5 : ZMod 115123) ^ 42 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_122663 : Nat.Prime 122663 := by
  apply prime_of_witness (a := (5 : ZMod 122663))
  · change (5 : ZMod 122663) ^ 122662 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 61331) 1 primality_2 ?_ ?_
    · change (5 : ZMod 122663) ^ 61331 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 61331) (rest := 1) 1 primality_61331 ?_ ?_
    · change (5 : ZMod 122663) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_134443 : Nat.Prime 134443 := by
  apply prime_of_witness (a := (5 : ZMod 134443))
  · change (5 : ZMod 134443) ^ 134442 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 67221) 1 primality_2 ?_ ?_
    · change (5 : ZMod 134443) ^ 67221 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 7469) 2 primality_3 ?_ ?_
    · change (5 : ZMod 134443) ^ 44814 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 1067) 1 primality_7 ?_ ?_
    · change (5 : ZMod 134443) ^ 19206 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 97) 1 primality_11 ?_ ?_
    · change (5 : ZMod 134443) ^ 12222 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 97) (rest := 1) 1 primality_97 ?_ ?_
    · change (5 : ZMod 134443) ^ 1386 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_268613 : Nat.Prime 268613 := by
  apply prime_of_witness (a := (2 : ZMod 268613))
  · change (2 : ZMod 268613) ^ 268612 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 67153) 2 primality_2 ?_ ?_
    · change (2 : ZMod 268613) ^ 134306 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 67153) (rest := 1) 1 primality_67153 ?_ ?_
    · change (2 : ZMod 268613) ^ 4 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_527159 : Nat.Prime 527159 := by
  apply prime_of_witness (a := (17 : ZMod 527159))
  · change (17 : ZMod 527159) ^ 527158 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 263579) 1 primality_2 ?_ ?_
    · change (17 : ZMod 527159) ^ 263579 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 229) (rest := 1151) 1 primality_229 ?_ ?_
    · change (17 : ZMod 527159) ^ 2302 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1151) (rest := 1) 1 primality_1151 ?_ ?_
    · change (17 : ZMod 527159) ^ 458 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_537773 : Nat.Prime 537773 := by
  apply prime_of_witness (a := (2 : ZMod 537773))
  · change (2 : ZMod 537773) ^ 537772 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 134443) 2 primality_2 ?_ ?_
    · change (2 : ZMod 537773) ^ 268886 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 134443) (rest := 1) 1 primality_134443 ?_ ?_
    · change (2 : ZMod 537773) ^ 4 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_989623 : Nat.Prime 989623 := by
  apply prime_of_witness (a := (6 : ZMod 989623))
  · change (6 : ZMod 989623) ^ 989622 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 494811) 1 primality_2 ?_ ?_
    · change (6 : ZMod 989623) ^ 494811 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 54979) 2 primality_3 ?_ ?_
    · change (6 : ZMod 989623) ^ 329874 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 54979) (rest := 1) 1 primality_54979 ?_ ?_
    · change (6 : ZMod 989623) ^ 18 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1053697 : Nat.Prime 1053697 := by
  apply prime_of_witness (a := (5 : ZMod 1053697))
  · change (5 : ZMod 1053697) ^ 1053696 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1029) 10 primality_2 ?_ ?_
    · change (5 : ZMod 1053697) ^ 526848 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 343) 1 primality_3 ?_ ?_
    · change (5 : ZMod 1053697) ^ 351232 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 1) 3 primality_7 ?_ ?_
    · change (5 : ZMod 1053697) ^ 150528 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_4352839 : Nat.Prime 4352839 := by
  apply prime_of_witness (a := (3 : ZMod 4352839))
  · change (3 : ZMod 4352839) ^ 4352838 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2176419) 1 primality_2 ?_ ?_
    · change (3 : ZMod 4352839) ^ 2176419 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 725473) 1 primality_3 ?_ ?_
    · change (3 : ZMod 4352839) ^ 1450946 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 103639) 1 primality_7 ?_ ?_
    · change (3 : ZMod 4352839) ^ 621834 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 61) (rest := 1699) 1 primality_61 ?_ ?_
    · change (3 : ZMod 4352839) ^ 71358 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1699) (rest := 1) 1 primality_1699 ?_ ?_
    · change (3 : ZMod 4352839) ^ 2562 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_4468847 : Nat.Prime 4468847 := by
  apply prime_of_witness (a := (5 : ZMod 4468847))
  · change (5 : ZMod 4468847) ^ 4468846 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2234423) 1 primality_2 ?_ ?_
    · change (5 : ZMod 4468847) ^ 2234423 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 101) (rest := 22123) 1 primality_101 ?_ ?_
    · change (5 : ZMod 4468847) ^ 44246 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 22123) (rest := 1) 1 primality_22123 ?_ ?_
    · change (5 : ZMod 4468847) ^ 202 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_6694217 : Nat.Prime 6694217 := by
  apply prime_of_witness (a := (3 : ZMod 6694217))
  · change (3 : ZMod 6694217) ^ 6694216 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 836777) 3 primality_2 ?_ ?_
    · change (3 : ZMod 6694217) ^ 3347108 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 727) (rest := 1151) 1 primality_727 ?_ ?_
    · change (3 : ZMod 6694217) ^ 9208 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1151) (rest := 1) 1 primality_1151 ?_ ?_
    · change (3 : ZMod 6694217) ^ 5816 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_29911487 : Nat.Prime 29911487 := by
  apply prime_of_witness (a := (5 : ZMod 29911487))
  · change (5 : ZMod 29911487) ^ 29911486 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 14955743) 1 primality_2 ?_ ?_
    · change (5 : ZMod 29911487) ^ 14955743 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 1359613) 1 primality_11 ?_ ?_
    · change (5 : ZMod 29911487) ^ 2719226 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 317) (rest := 4289) 1 primality_317 ?_ ?_
    · change (5 : ZMod 29911487) ^ 94358 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4289) (rest := 1) 1 primality_4289 ?_ ?_
    · change (5 : ZMod 29911487) ^ 6974 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_35750777 : Nat.Prime 35750777 := by
  apply prime_of_witness (a := (3 : ZMod 35750777))
  · change (3 : ZMod 35750777) ^ 35750776 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4468847) 3 primality_2 ?_ ?_
    · change (3 : ZMod 35750777) ^ 17875388 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4468847) (rest := 1) 1 primality_4468847 ?_ ?_
    · change (3 : ZMod 35750777) ^ 8 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_119473763 : Nat.Prime 119473763 := by
  apply prime_of_witness (a := (2 : ZMod 119473763))
  · change (2 : ZMod 119473763) ^ 119473762 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 59736881) 1 primality_2 ?_ ?_
    · change (2 : ZMod 119473763) ^ 59736881 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 487) (rest := 122663) 1 primality_487 ?_ ?_
    · change (2 : ZMod 119473763) ^ 245326 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 122663) (rest := 1) 1 primality_122663 ?_ ?_
    · change (2 : ZMod 119473763) ^ 974 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_137811049 : Nat.Prime 137811049 := by
  apply prime_of_witness (a := (7 : ZMod 137811049))
  · change (7 : ZMod 137811049) ^ 137811048 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 17226381) 3 primality_2 ?_ ?_
    · change (7 : ZMod 137811049) ^ 68905524 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 5742127) 1 primality_3 ?_ ?_
    · change (7 : ZMod 137811049) ^ 45937016 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 251) (rest := 22877) 1 primality_251 ?_ ?_
    · change (7 : ZMod 137811049) ^ 549048 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 22877) (rest := 1) 1 primality_22877 ?_ ?_
    · change (7 : ZMod 137811049) ^ 6024 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_715015541 : Nat.Prime 715015541 := by
  apply prime_of_witness (a := (2 : ZMod 715015541))
  · change (2 : ZMod 715015541) ^ 715015540 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 178753885) 2 primality_2 ?_ ?_
    · change (2 : ZMod 715015541) ^ 357507770 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 35750777) 1 primality_5 ?_ ?_
    · change (2 : ZMod 715015541) ^ 143003108 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 35750777) (rest := 1) 1 primality_35750777 ?_ ?_
    · change (2 : ZMod 715015541) ^ 20 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_17063537291 : Nat.Prime 17063537291 := by
  apply prime_of_witness (a := (2 : ZMod 17063537291))
  · change (2 : ZMod 17063537291) ^ 17063537290 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8531768645) 1 primality_2 ?_ ?_
    · change (2 : ZMod 17063537291) ^ 8531768645 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 1706353729) 1 primality_5 ?_ ?_
    · change (2 : ZMod 17063537291) ^ 3412707458 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 89808091) 1 primality_19 ?_ ?_
    · change (2 : ZMod 17063537291) ^ 898080910 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 167) (rest := 537773) 1 primality_167 ?_ ?_
    · change (2 : ZMod 17063537291) ^ 102176870 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 537773) (rest := 1) 1 primality_537773 ?_ ?_
    · change (2 : ZMod 17063537291) ^ 31730 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_21595174753 : Nat.Prime 21595174753 := by
  apply prime_of_witness (a := (5 : ZMod 21595174753))
  · change (5 : ZMod 21595174753) ^ 21595174752 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 674849211) 5 primality_2 ?_ ?_
    · change (5 : ZMod 21595174753) ^ 10797587376 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 224949737) 1 primality_3 ?_ ?_
    · change (5 : ZMod 21595174753) ^ 7198391584 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2381) (rest := 94477) 1 primality_2381 ?_ ?_
    · change (5 : ZMod 21595174753) ^ 9069792 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 94477) (rest := 1) 1 primality_94477 ?_ ?_
    · change (5 : ZMod 21595174753) ^ 228576 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_8767640949719 : Nat.Prime 8767640949719 := by
  apply prime_of_witness (a := (7 : ZMod 8767640949719))
  · change (7 : ZMod 8767640949719) ^ 8767640949718 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 4383820474859) 1 primality_2 ?_ ?_
    · change (7 : ZMod 8767640949719) ^ 4383820474859 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 626260067837) 1 primality_7 ?_ ?_
    · change (7 : ZMod 8767640949719) ^ 1252520135674 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29) (rest := 21595174753) 1 primality_29 ?_ ?_
    · change (7 : ZMod 8767640949719) ^ 302332446542 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 21595174753) (rest := 1) 1 primality_21595174753 ?_ ?_
    · change (7 : ZMod 8767640949719) ^ 406 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_22680942444421 : Nat.Prime 22680942444421 := by
  apply prime_of_witness (a := (6 : ZMod 22680942444421))
  · change (6 : ZMod 22680942444421) ^ 22680942444420 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 5670235611105) 2 primality_2 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 11340471222210 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 1890078537035) 1 primality_3 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 7560314148140 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 378015707407) 1 primality_5 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 4536188488884 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 29078131339) 1 primality_13 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 1744687880340 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 211) (rest := 137811049) 1 primality_211 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 107492618220 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 137811049) (rest := 1) 1 primality_137811049 ?_ ?_
    · change (6 : ZMod 22680942444421) ^ 164580 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_117533644860409 : Nat.Prime 117533644860409 := by
  apply prime_of_witness (a := (17 : ZMod 117533644860409))
  · change (17 : ZMod 117533644860409) ^ 117533644860408 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 14691705607551) 3 primality_2 ?_ ?_
    · change (17 : ZMod 117533644860409) ^ 58766822430204 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 4897235202517) 1 primality_3 ?_ ?_
    · change (17 : ZMod 117533644860409) ^ 39177881620136 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 699605028931) 1 primality_7 ?_ ?_
    · change (17 : ZMod 117533644860409) ^ 16790520694344 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 41) (rest := 17063537291) 1 primality_41 ?_ ?_
    · change (17 : ZMod 117533644860409) ^ 2866674264888 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17063537291) (rest := 1) 1 primality_17063537291 ?_ ?_
    · change (17 : ZMod 117533644860409) ^ 6888 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_273609744003353 : Nat.Prime 273609744003353 := by
  apply prime_of_witness (a := (3 : ZMod 273609744003353))
  · change (3 : ZMod 273609744003353) ^ 273609744003352 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 34201218000419) 3 primality_2 ?_ ?_
    · change (3 : ZMod 273609744003353) ^ 136804872001676 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 269) (rest := 127142074351) 1 primality_269 ?_ ?_
    · change (3 : ZMod 273609744003353) ^ 1017136594808 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29209) (rest := 4352839) 1 primality_29209 ?_ ?_
    · change (3 : ZMod 273609744003353) ^ 9367309528 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 4352839) (rest := 1) 1 primality_4352839 ?_ ?_
    · change (3 : ZMod 273609744003353) ^ 62857768 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1311962418885289 : Nat.Prime 1311962418885289 := by
  apply prime_of_witness (a := (7 : ZMod 1311962418885289))
  · change (7 : ZMod 1311962418885289) ^ 1311962418885288 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 163995302360661) 3 primality_2 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 655981209442644 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 54665100786887) 1 primality_3 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 437320806295096 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 53) (rest := 1031416995979) 1 primality_53 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 24754007903496 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 89) (rest := 11588955011) 1 primality_89 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 14741150773992 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 97) (rest := 119473763) 1 primality_97 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 13525385761704 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 119473763) (rest := 1) 1 primality_119473763 ?_ ?_
    · change (7 : ZMod 1311962418885289) ^ 10981176 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_269073274042683646769 : Nat.Prime 269073274042683646769 := by
  apply prime_of_witness (a := (3 : ZMod 269073274042683646769))
  · change (3 : ZMod 269073274042683646769) ^ 269073274042683646768 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 16817079627667727923) 4 primality_2 ?_ ?_
    · change (3 : ZMod 269073274042683646769) ^ 134536637021341823384 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 317) (rest := 53050724377500719) 1 primality_317 ?_ ?_
    · change (3 : ZMod 269073274042683646769) ^ 848811590040011504 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2339) (rest := 22680942444421) 1 primality_2339 ?_ ?_
    · change (3 : ZMod 269073274042683646769) ^ 115037740078103312 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 22680942444421) (rest := 1) 1 primality_22680942444421 ?_ ?_
    · change (3 : ZMod 269073274042683646769) ^ 11863408 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_67914824884049486427247 : Nat.Prime 67914824884049486427247 := by
  apply prime_of_witness (a := (3 : ZMod 67914824884049486427247))
  · change (3 : ZMod 67914824884049486427247) ^ 67914824884049486427246 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 33957412442024743213623) 1 primality_2 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 33957412442024743213623 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 3773045826891638134847) 2 primality_3 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 22638274961349828809082 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3457) (rest := 1091421992158414271) 1 primality_3457 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 19645595858851456878 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 36871) (rest := 29601095499401) 1 primality_36871 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 1841957768545726626 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 989623) (rest := 29911487) 1 primality_989623 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 68626966919776002 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29911487) (rest := 1) 1 primality_29911487 ?_ ?_
    · change (3 : ZMod 67914824884049486427247) ^ 2270526533303058 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_555895418495368018534133 : Nat.Prime 555895418495368018534133 := by
  apply prime_of_witness (a := (2 : ZMod 555895418495368018534133))
  · change (2 : ZMod 555895418495368018534133) ^ 555895418495368018534132 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 138973854623842004633533) 2 primality_2 ?_ ?_
    · change (2 : ZMod 555895418495368018534133) ^ 277947709247684009267066 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2243) (rest := 61958918690968348031) 1 primality_2243 ?_ ?_
    · change (2 : ZMod 555895418495368018534133) ^ 247835674763873392124 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 527159) (rest := 117533644860409) 1 primality_527159 ?_ ?_
    · change (2 : ZMod 555895418495368018534133) ^ 1054511861687589548 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 117533644860409) (rest := 1) 1 primality_117533644860409 ?_ ?_
    · change (2 : ZMod 555895418495368018534133) ^ 4729670548 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1250764691614578041701799 : Nat.Prime 1250764691614578041701799 := by
  apply prime_of_witness (a := (17 : ZMod 1250764691614578041701799))
  · change (17 : ZMod 1250764691614578041701799) ^ 1250764691614578041701798 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 625382345807289020850899) 1 primality_2 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 625382345807289020850899 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 71) (rest := 8808202053623789026069) 1 primality_71 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 17616404107247578052138 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 10847) (rest := 812040384772175627) 1 primality_10847 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 115309734637648939034 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 115123) (rest := 7053676370249) 1 primality_115123 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 10864594317508908226 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1053697) (rest := 6694217) 1 primality_1053697 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 1187025009670311334 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6694217) (rest := 1) 1 primality_6694217 ?_ ?_
    · change (17 : ZMod 1250764691614578041701799) ^ 186842567489906294 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1500917629937493650042159 : Nat.Prime 1500917629937493650042159 := by
  apply prime_of_witness (a := (53 : ZMod 1500917629937493650042159))
  · change (53 : ZMod 1500917629937493650042159) ^ 1500917629937493650042158 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 750458814968746825021079) 1 primality_2 ?_ ?_
    · change (53 : ZMod 1500917629937493650042159) ^ 750458814968746825021079 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 10211) (rest := 73495134165972659389) 1 primality_10211 ?_ ?_
    · change (53 : ZMod 1500917629937493650042159) ^ 146990268331945318778 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 268613) (rest := 273609744003353) 1 primality_268613 ?_ ?_
    · change (53 : ZMod 1500917629937493650042159) ^ 5587658192036474966 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 273609744003353) (rest := 1) 1 primality_273609744003353 ?_ ?_
    · change (53 : ZMod 1500917629937493650042159) ^ 5485614686 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1876147037421867062552699 : Nat.Prime 1876147037421867062552699 := by
  apply prime_of_witness (a := (2 : ZMod 1876147037421867062552699))
  · change (2 : ZMod 1876147037421867062552699) ^ 1876147037421867062552698 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 938073518710933531276349) 1 primality_2 ?_ ?_
    · change (2 : ZMod 1876147037421867062552699) ^ 938073518710933531276349 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 715015541) (rest := 1311962418885289) 1 primality_715015541 ?_ ?_
    · change (2 : ZMod 1876147037421867062552699) ^ 2623924837770578 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1311962418885289) (rest := 1) 1 primality_1311962418885289 ?_ ?_
    · change (2 : ZMod 1876147037421867062552699) ^ 1430031082 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2144168042767848071488799 : Nat.Prime 2144168042767848071488799 := by
  apply prime_of_witness (a := (47 : ZMod 2144168042767848071488799))
  · change (47 : ZMod 2144168042767848071488799) ^ 2144168042767848071488798 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1072084021383924035744399) 1 primality_2 ?_ ?_
    · change (47 : ZMod 2144168042767848071488799) ^ 1072084021383924035744399 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2707) (rest := 396041382114489854357) 1 primality_2707 ?_ ?_
    · change (47 : ZMod 2144168042767848071488799) ^ 792082764228979708714 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3163) (rest := 125210680402937039) 1 primality_3163 ?_ ?_
    · change (47 : ZMod 2144168042767848071488799) ^ 677890623701501129146 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 14281) (rest := 8767640949719) 1 primality_14281 ?_ ?_
    · change (47 : ZMod 2144168042767848071488799) ^ 150141309625925920558 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 8767640949719) (rest := 1) 1 primality_8767640949719 ?_ ?_
    · change (47 : ZMod 2144168042767848071488799) ^ 244554727442 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2501529383229156083403599 : Nat.Prime 2501529383229156083403599 := by
  apply prime_of_witness (a := (47 : ZMod 2501529383229156083403599))
  · change (47 : ZMod 2501529383229156083403599) ^ 2501529383229156083403598 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1250764691614578041701799) 1 primality_2 ?_ ?_
    · change (47 : ZMod 2501529383229156083403599) ^ 1250764691614578041701799 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1250764691614578041701799) (rest := 1) 1 primality_1250764691614578041701799 ?_ ?_
    · change (47 : ZMod 2501529383229156083403599) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_3001835259874987300084319 : Nat.Prime 3001835259874987300084319 := by
  apply prime_of_witness (a := (17 : ZMod 3001835259874987300084319))
  · change (17 : ZMod 3001835259874987300084319) ^ 3001835259874987300084318 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1500917629937493650042159) 1 primality_2 ?_ ?_
    · change (17 : ZMod 3001835259874987300084319) ^ 1500917629937493650042159 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1500917629937493650042159) (rest := 1) 1 primality_1500917629937493650042159 ?_ ?_
    · change (17 : ZMod 3001835259874987300084319) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_3752294074843734125105399 : Nat.Prime 3752294074843734125105399 := by
  apply prime_of_witness (a := (41 : ZMod 3752294074843734125105399))
  · change (41 : ZMod 3752294074843734125105399) ^ 3752294074843734125105398 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1876147037421867062552699) 1 primality_2 ?_ ?_
    · change (41 : ZMod 3752294074843734125105399) ^ 1876147037421867062552699 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1876147037421867062552699) (rest := 1) 1 primality_1876147037421867062552699 ?_ ?_
    · change (41 : ZMod 3752294074843734125105399) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_5003058766458312166807199 : Nat.Prime 5003058766458312166807199 := by
  apply prime_of_witness (a := (41 : ZMod 5003058766458312166807199))
  · change (41 : ZMod 5003058766458312166807199) ^ 5003058766458312166807198 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 2501529383229156083403599) 1 primality_2 ?_ ?_
    · change (41 : ZMod 5003058766458312166807199) ^ 2501529383229156083403599 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2501529383229156083403599) (rest := 1) 1 primality_2501529383229156083403599 ?_ ?_
    · change (41 : ZMod 5003058766458312166807199) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_7504588149687468250210799 : Nat.Prime 7504588149687468250210799 := by
  apply prime_of_witness (a := (17 : ZMod 7504588149687468250210799))
  · change (17 : ZMod 7504588149687468250210799) ^ 7504588149687468250210798 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3752294074843734125105399) 1 primality_2 ?_ ?_
    · change (17 : ZMod 7504588149687468250210799) ^ 3752294074843734125105399 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3752294074843734125105399) (rest := 1) 1 primality_3752294074843734125105399 ?_ ?_
    · change (17 : ZMod 7504588149687468250210799) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_15009176299374936500421599 : Nat.Prime 15009176299374936500421599 := by
  apply prime_of_witness (a := (17 : ZMod 15009176299374936500421599))
  · change (17 : ZMod 15009176299374936500421599) ^ 15009176299374936500421598 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 7504588149687468250210799) 1 primality_2 ?_ ?_
    · change (17 : ZMod 15009176299374936500421599) ^ 7504588149687468250210799 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7504588149687468250210799) (rest := 1) 1 primality_7504588149687468250210799 ?_ ?_
    · change (17 : ZMod 15009176299374936500421599) ^ 2 ≠ 1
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

/-- Endpoint with thirteen successful predecessor tests. -/
abbrev nearMiss : ℕ := 15009176299374936500421600

/-- Exact divisor count at offset 1. -/
theorem offset_1 : σ 0 (nearMiss - 1) = 2 := by
  apply count_prime_power_mul (p := 15009176299374936500421599) (e := 1) (m := 1) (c := 1) primality_15009176299374936500421599 (by decide)
  simp

/-- Exact divisor count at offset 2. -/
theorem offset_2 : σ 0 (nearMiss - 2) = 4 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 7504588149687468250210799) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 7504588149687468250210799) (e := 1) (m := 1) (c := 1) primality_7504588149687468250210799 (by decide)
  simp

/-- Exact divisor count at offset 3. -/
theorem offset_3 : σ 0 (nearMiss - 3) = 4 := by
  apply count_prime_power_mul (p := 3) (e := 1) (m := 5003058766458312166807199) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 5003058766458312166807199) (e := 1) (m := 1) (c := 1) primality_5003058766458312166807199 (by decide)
  simp

/-- Exact divisor count at offset 4. -/
theorem offset_4 : σ 0 (nearMiss - 4) = 6 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 3752294074843734125105399) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 3752294074843734125105399) (e := 1) (m := 1) (c := 1) primality_3752294074843734125105399 (by decide)
  simp

/-- Exact divisor count at offset 5. -/
theorem offset_5 : σ 0 (nearMiss - 5) = 4 := by
  apply count_prime_power_mul (p := 5) (e := 1) (m := 3001835259874987300084319) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 3001835259874987300084319) (e := 1) (m := 1) (c := 1) primality_3001835259874987300084319 (by decide)
  simp

/-- Exact divisor count at offset 6. -/
theorem offset_6 : σ 0 (nearMiss - 6) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 7504588149687468250210797) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 2501529383229156083403599) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 2501529383229156083403599) (e := 1) (m := 1) (c := 1) primality_2501529383229156083403599 (by decide)
  simp

/-- Exact divisor count at offset 7. -/
theorem offset_7 : σ 0 (nearMiss - 7) = 4 := by
  apply count_prime_power_mul (p := 7) (e := 1) (m := 2144168042767848071488799) (c := 2) primality_7 (by decide)
  apply count_prime_power_mul (p := 2144168042767848071488799) (e := 1) (m := 1) (c := 1) primality_2144168042767848071488799 (by decide)
  simp

/-- Exact divisor count at offset 8. -/
theorem offset_8 : σ 0 (nearMiss - 8) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 3) (m := 1876147037421867062552699) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 1876147037421867062552699) (e := 1) (m := 1) (c := 1) primality_1876147037421867062552699 (by decide)
  simp

/-- Exact divisor count at offset 9. -/
theorem offset_9 : σ 0 (nearMiss - 9) = 8 := by
  apply count_prime_power_mul (p := 3) (e := 3) (m := 555895418495368018534133) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 555895418495368018534133) (e := 1) (m := 1) (c := 1) primality_555895418495368018534133 (by decide)
  simp

/-- Exact divisor count at offset 10. -/
theorem offset_10 : σ 0 (nearMiss - 10) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 7504588149687468250210795) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 5) (e := 1) (m := 1500917629937493650042159) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 1500917629937493650042159) (e := 1) (m := 1) (c := 1) primality_1500917629937493650042159 (by decide)
  simp

/-- Exact divisor count at offset 11. -/
theorem offset_11 : σ 0 (nearMiss - 11) = 12 := by
  apply count_prime_power_mul (p := 11) (e := 2) (m := 124042779333677161160509) (c := 4) primality_11 (by decide)
  apply count_prime_power_mul (p := 461) (e := 1) (m := 269073274042683646769) (c := 2) primality_461 (by decide)
  apply count_prime_power_mul (p := 269073274042683646769) (e := 1) (m := 1) (c := 1) primality_269073274042683646769 (by decide)
  simp

/-- Exact divisor count at offset 12. -/
theorem offset_12 : σ 0 (nearMiss - 12) = 12 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 3752294074843734125105397) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 1250764691614578041701799) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 1250764691614578041701799) (e := 1) (m := 1) (c := 1) primality_1250764691614578041701799 (by decide)
  simp

/-- Exact divisor count at offset 13. -/
theorem offset_13 : σ 0 (nearMiss - 13) = 8 := by
  apply count_prime_power_mul (p := 13) (e := 1) (m := 1154552023028841269263199) (c := 4) primality_13 (by decide)
  apply count_prime_power_mul (p := 17) (e := 1) (m := 67914824884049486427247) (c := 2) primality_17 (by decide)
  apply count_prime_power_mul (p := 67914824884049486427247) (e := 1) (m := 1) (c := 1) primality_67914824884049486427247 (by decide)
  simp

/-- Exact divisor count at offset 14. -/
theorem offset_14 : σ 0 (nearMiss - 14) = 64 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 7504588149687468250210793) (c := 32) primality_2 (by decide)
  apply count_prime_power_mul (p := 7) (e := 1) (m := 1072084021383924035744399) (c := 16) primality_7 (by decide)
  apply count_prime_power_mul (p := 2707) (e := 1) (m := 396041382114489854357) (c := 8) primality_2707 (by decide)
  apply count_prime_power_mul (p := 3163) (e := 1) (m := 125210680402937039) (c := 4) primality_3163 (by decide)
  apply count_prime_power_mul (p := 14281) (e := 1) (m := 8767640949719) (c := 2) primality_14281 (by decide)
  apply count_prime_power_mul (p := 8767640949719) (e := 1) (m := 1) (c := 1) primality_8767640949719 (by decide)
  simp

/-- The first thirteen positive shifts meet the canonical budget. -/
theorem thirteen_pass : ∀ k : ℕ, 1 ≤ k → k < 14 → σ 0 (nearMiss - k) ≤ k+2 := by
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
  · rw [offset_13]
    decide

/-- Shift fourteen is the first strict divisor-budget failure. -/
theorem first_failure_at_fourteen :
    (∀ k : ℕ, 1 ≤ k → k < 14 → σ 0 (nearMiss-k) ≤ k+2) ∧
    14+2 < σ 0 (nearMiss-14) := by
  refine ⟨thirteen_pass, ?_⟩
  rw [offset_14]
  decide

#print axioms W49.Erdos647ThirteenPass.offset_14
#print axioms W49.Erdos647ThirteenPass.thirteen_pass
#print axioms W49.Erdos647ThirteenPass.first_failure_at_fourteen
end W49.Erdos647ThirteenPass
