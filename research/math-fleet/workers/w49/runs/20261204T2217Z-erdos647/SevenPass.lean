import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! A concrete endpoint for Erdős 647 passing the first seven tests.
The primality certificates below exhibit an element of full order modulo each
large prime. All modular powers are reduced using proofs of binary modular
exponentiation. The divisor counts follow from multiplicativity on coprime
prime powers. -/

open ArithmeticFunction.sigma

namespace W49.Erdos647SevenPass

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

private theorem primality_31 : Nat.Prime 31 := by
  norm_num

private theorem primality_43 : Nat.Prime 43 := by
  norm_num

private theorem primality_53 : Nat.Prime 53 := by
  norm_num

private theorem primality_71 : Nat.Prime 71 := by
  norm_num

private theorem primality_73 : Nat.Prime 73 := by
  norm_num

private theorem primality_89 : Nat.Prime 89 := by
  norm_num

private theorem primality_113 : Nat.Prime 113 := by
  norm_num

private theorem primality_181 : Nat.Prime 181 := by
  norm_num

private theorem primality_191 : Nat.Prime 191 := by
  norm_num

private theorem primality_211 : Nat.Prime 211 := by
  norm_num

private theorem primality_263 : Nat.Prime 263 := by
  norm_num

private theorem primality_313 : Nat.Prime 313 := by
  norm_num

private theorem primality_317 : Nat.Prime 317 := by
  norm_num

private theorem primality_373 : Nat.Prime 373 := by
  norm_num

private theorem primality_541 : Nat.Prime 541 := by
  norm_num

private theorem primality_557 : Nat.Prime 557 := by
  norm_num

private theorem primality_751 : Nat.Prime 751 := by
  norm_num

private theorem primality_877 : Nat.Prime 877 := by
  norm_num

private theorem primality_1123 : Nat.Prime 1123 := by
  norm_num

private theorem primality_1201 : Nat.Prime 1201 := by
  norm_num

private theorem primality_6971 : Nat.Prime 6971 := by
  norm_num

private theorem primality_21019 : Nat.Prime 21019 := by
  apply prime_of_witness (a := (2 : ZMod 21019))
  · change (2 : ZMod 21019) ^ 21018 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 10509) 1 primality_2 ?_ ?_
    · change (2 : ZMod 21019) ^ 10509 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 3503) 1 primality_3 ?_ ?_
    · change (2 : ZMod 21019) ^ 7006 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 31) (rest := 113) 1 primality_31 ?_ ?_
    · change (2 : ZMod 21019) ^ 678 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 113) (rest := 1) 1 primality_113 ?_ ?_
    · change (2 : ZMod 21019) ^ 186 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_40343 : Nat.Prime 40343 := by
  apply prime_of_witness (a := (5 : ZMod 40343))
  · change (5 : ZMod 40343) ^ 40342 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 20171) 1 primality_2 ?_ ?_
    · change (5 : ZMod 40343) ^ 20171 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 23) (rest := 877) 1 primality_23 ?_ ?_
    · change (5 : ZMod 40343) ^ 1754 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 877) (rest := 1) 1 primality_877 ?_ ?_
    · change (5 : ZMod 40343) ^ 46 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_43237 : Nat.Prime 43237 := by
  apply prime_of_witness (a := (2 : ZMod 43237))
  · change (2 : ZMod 43237) ^ 43236 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 10809) 2 primality_2 ?_ ?_
    · change (2 : ZMod 43237) ^ 21618 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 1201) 2 primality_3 ?_ ?_
    · change (2 : ZMod 43237) ^ 14412 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1201) (rest := 1) 1 primality_1201 ?_ ?_
    · change (2 : ZMod 43237) ^ 36 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_66089 : Nat.Prime 66089 := by
  apply prime_of_witness (a := (3 : ZMod 66089))
  · change (3 : ZMod 66089) ^ 66088 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 8261) 3 primality_2 ?_ ?_
    · change (3 : ZMod 66089) ^ 33044 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 751) 1 primality_11 ?_ ?_
    · change (3 : ZMod 66089) ^ 6008 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 751) (rest := 1) 1 primality_751 ?_ ?_
    · change (3 : ZMod 66089) ^ 88 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_80687 : Nat.Prime 80687 := by
  apply prime_of_witness (a := (5 : ZMod 80687))
  · change (5 : ZMod 80687) ^ 80686 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 40343) 1 primality_2 ?_ ?_
    · change (5 : ZMod 80687) ^ 40343 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 40343) (rest := 1) 1 primality_40343 ?_ ?_
    · change (5 : ZMod 80687) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_135043 : Nat.Prime 135043 := by
  apply prime_of_witness (a := (2 : ZMod 135043))
  · change (2 : ZMod 135043) ^ 135042 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 67521) 1 primality_2 ?_ ?_
    · change (2 : ZMod 135043) ^ 67521 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 22507) 1 primality_3 ?_ ?_
    · change (2 : ZMod 135043) ^ 45014 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 71) (rest := 317) 1 primality_71 ?_ ?_
    · change (2 : ZMod 135043) ^ 1902 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 317) (rest := 1) 1 primality_317 ?_ ?_
    · change (2 : ZMod 135043) ^ 426 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_484123 : Nat.Prime 484123 := by
  apply prime_of_witness (a := (2 : ZMod 484123))
  · change (2 : ZMod 484123) ^ 484122 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 242061) 1 primality_2 ?_ ?_
    · change (2 : ZMod 484123) ^ 242061 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 80687) 1 primality_3 ?_ ?_
    · change (2 : ZMod 484123) ^ 161374 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 80687) (rest := 1) 1 primality_80687 ?_ ?_
    · change (2 : ZMod 484123) ^ 6 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_540173 : Nat.Prime 540173 := by
  apply prime_of_witness (a := (2 : ZMod 540173))
  · change (2 : ZMod 540173) ^ 540172 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 135043) 2 primality_2 ?_ ?_
    · change (2 : ZMod 540173) ^ 270086 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 135043) (rest := 1) 1 primality_135043 ?_ ?_
    · change (2 : ZMod 540173) ^ 4 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_793069 : Nat.Prime 793069 := by
  apply prime_of_witness (a := (6 : ZMod 793069))
  · change (6 : ZMod 793069) ^ 793068 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 198267) 2 primality_2 ?_ ?_
    · change (6 : ZMod 793069) ^ 396534 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 66089) 1 primality_3 ?_ ?_
    · change (6 : ZMod 793069) ^ 264356 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 66089) (rest := 1) 1 primality_66089 ?_ ?_
    · change (6 : ZMod 793069) ^ 12 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1147841 : Nat.Prime 1147841 := by
  apply prime_of_witness (a := (6 : ZMod 1147841))
  · change (6 : ZMod 1147841) ^ 1147840 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 17935) 6 primality_2 ?_ ?_
    · change (6 : ZMod 1147841) ^ 573920 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 3587) 1 primality_5 ?_ ?_
    · change (6 : ZMod 1147841) ^ 229568 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 17) (rest := 211) 1 primality_17 ?_ ?_
    · change (6 : ZMod 1147841) ^ 67520 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 211) (rest := 1) 1 primality_211 ?_ ?_
    · change (6 : ZMod 1147841) ^ 5440 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_7249841 : Nat.Prime 7249841 := by
  apply prime_of_witness (a := (6 : ZMod 7249841))
  · change (6 : ZMod 7249841) ^ 7249840 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 453115) 4 primality_2 ?_ ?_
    · change (6 : ZMod 7249841) ^ 3624920 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 90623) 1 primality_5 ?_ ?_
    · change (6 : ZMod 7249841) ^ 1449968 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 6971) 1 primality_13 ?_ ?_
    · change (6 : ZMod 7249841) ^ 557680 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 6971) (rest := 1) 1 primality_6971 ?_ ?_
    · change (6 : ZMod 7249841) ^ 1040 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_13083401 : Nat.Prime 13083401 := by
  apply prime_of_witness (a := (3 : ZMod 13083401))
  · change (3 : ZMod 13083401) ^ 13083400 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1635425) 3 primality_2 ?_ ?_
    · change (3 : ZMod 13083401) ^ 6541700 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 65417) 2 primality_5 ?_ ?_
    · change (3 : ZMod 13083401) ^ 2616680 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 5947) 1 primality_11 ?_ ?_
    · change (3 : ZMod 13083401) ^ 1189400 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 19) (rest := 313) 1 primality_19 ?_ ?_
    · change (3 : ZMod 13083401) ^ 688600 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 313) (rest := 1) 1 primality_313 ?_ ?_
    · change (3 : ZMod 13083401) ^ 41800 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_22205933 : Nat.Prime 22205933 := by
  apply prime_of_witness (a := (3 : ZMod 22205933))
  · change (3 : ZMod 22205933) ^ 22205932 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 5551483) 2 primality_2 ?_ ?_
    · change (3 : ZMod 22205933) ^ 11102966 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 793069) 1 primality_7 ?_ ?_
    · change (3 : ZMod 22205933) ^ 3172276 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 793069) (rest := 1) 1 primality_793069 ?_ ?_
    · change (3 : ZMod 22205933) ^ 28 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_340863949 : Nat.Prime 340863949 := by
  apply prime_of_witness (a := (2 : ZMod 340863949))
  · change (2 : ZMod 340863949) ^ 340863948 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 85215987) 2 primality_2 ?_ ?_
    · change (2 : ZMod 340863949) ^ 170431974 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 9468443) 2 primality_3 ?_ ?_
    · change (2 : ZMod 340863949) ^ 113621316 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 89) (rest := 106387) 1 primality_89 ?_ ?_
    · change (2 : ZMod 340863949) ^ 3829932 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 191) (rest := 557) 1 primality_191 ?_ ?_
    · change (2 : ZMod 340863949) ^ 1784628 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 557) (rest := 1) 1 primality_557 ?_ ?_
    · change (2 : ZMod 340863949) ^ 611964 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_2174680517 : Nat.Prime 2174680517 := by
  apply prime_of_witness (a := (2 : ZMod 2174680517))
  · change (2 : ZMod 2174680517) ^ 2174680516 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 543670129) 2 primality_2 ?_ ?_
    · change (2 : ZMod 2174680517) ^ 1087340258 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1123) (rest := 484123) 1 primality_1123 ?_ ?_
    · change (2 : ZMod 2174680517) ^ 1936492 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 484123) (rest := 1) 1 primality_484123 ?_ ?_
    · change (2 : ZMod 2174680517) ^ 4492 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_7844327963 : Nat.Prime 7844327963 := by
  apply prime_of_witness (a := (2 : ZMod 7844327963))
  · change (2 : ZMod 7844327963) ^ 7844327962 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3922163981) 1 primality_2 ?_ ?_
    · change (2 : ZMod 7844327963) ^ 3922163981 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 541) (rest := 7249841) 1 primality_541 ?_ ?_
    · change (2 : ZMod 7844327963) ^ 14499682 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7249841) (rest := 1) 1 primality_7249841 ?_ ?_
    · change (2 : ZMod 7844327963) ^ 1082 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_13763737853 : Nat.Prime 13763737853 := by
  apply prime_of_witness (a := (2 : ZMod 13763737853))
  · change (2 : ZMod 13763737853) ^ 13763737852 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 3440934463) 2 primality_2 ?_ ?_
    · change (2 : ZMod 13763737853) ^ 6881868926 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 263) (rest := 13083401) 1 primality_263 ?_ ?_
    · change (2 : ZMod 13763737853) ^ 52333604 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13083401) (rest := 1) 1 primality_13083401 ?_ ?_
    · change (2 : ZMod 13763737853) ^ 1052 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_30245290051 : Nat.Prime 30245290051 := by
  apply prime_of_witness (a := (2 : ZMod 30245290051))
  · change (2 : ZMod 30245290051) ^ 30245290050 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 15122645025) 1 primality_2 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 15122645025 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 5040881675) 1 primality_3 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 10081763350 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 201635267) 2 primality_5 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 6049058010 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 53) (rest := 3804439) 1 primality_53 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 570665850 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 181) (rest := 21019) 1 primality_181 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 167101050 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 21019) (rest := 1) 1 primality_21019 ?_ ?_
    · change (2 : ZMod 30245290051) ^ 1438950 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_43236874789 : Nat.Prime 43236874789 := by
  apply prime_of_witness (a := (2 : ZMod 43236874789))
  · change (2 : ZMod 43236874789) ^ 43236874788 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 10809218697) 2 primality_2 ?_ ?_
    · change (2 : ZMod 43236874789) ^ 21618437394 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 3603072899) 1 primality_3 ?_ ?_
    · change (2 : ZMod 43236874789) ^ 14412291596 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43) (rest := 83792393) 1 primality_43 ?_ ?_
    · change (2 : ZMod 43236874789) ^ 1005508716 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 73) (rest := 1147841) 1 primality_73 ?_ ?_
    · change (2 : ZMod 43236874789) ^ 592285956 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1147841) (rest := 1) 1 primality_1147841 ?_ ?_
    · change (2 : ZMod 43236874789) ^ 37668 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_339250160653 : Nat.Prime 339250160653 := by
  apply prime_of_witness (a := (2 : ZMod 339250160653))
  · change (2 : ZMod 339250160653) ^ 339250160652 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 84812540163) 2 primality_2 ?_ ?_
    · change (2 : ZMod 339250160653) ^ 169625080326 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 28270846721) 1 primality_3 ?_ ?_
    · change (2 : ZMod 339250160653) ^ 113083386884 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13) (rest := 2174680517) 1 primality_13 ?_ ?_
    · change (2 : ZMod 339250160653) ^ 26096166204 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 2174680517) (rest := 1) 1 primality_2174680517 ?_ ?_
    · change (2 : ZMod 339250160653) ^ 156 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_29398421929573 : Nat.Prime 29398421929573 := by
  apply prime_of_witness (a := (2 : ZMod 29398421929573))
  · change (2 : ZMod 29398421929573) ^ 29398421929572 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 7349605482393) 2 primality_2 ?_ ?_
    · change (2 : ZMod 29398421929573) ^ 14699210964786 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 30245290051) 5 primality_3 ?_ ?_
    · change (2 : ZMod 29398421929573) ^ 9799473976524 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 30245290051) (rest := 1) 1 primality_30245290051 ?_ ?_
    · change (2 : ZMod 29398421929573) ^ 972 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1712180241644401 : Nat.Prime 1712180241644401 := by
  apply prime_of_witness (a := (19 : ZMod 1712180241644401))
  · change (19 : ZMod 1712180241644401) ^ 1712180241644400 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 107011265102775) 4 primality_2 ?_ ?_
    · change (19 : ZMod 1712180241644401) ^ 856090120822200 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 11890140566975) 2 primality_3 ?_ ?_
    · change (19 : ZMod 1712180241644401) ^ 570726747214800 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 475605622679) 2 primality_5 ?_ ?_
    · change (19 : ZMod 1712180241644401) ^ 342436048328880 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 11) (rest := 43236874789) 1 primality_11 ?_ ?_
    · change (19 : ZMod 1712180241644401) ^ 155652749240400 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43236874789) (rest := 1) 1 primality_43236874789 ?_ ?_
    · change (19 : ZMod 1712180241644401) ^ 39600 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_119852616915108071 : Nat.Prime 119852616915108071 := by
  apply prime_of_witness (a := (7 : ZMod 119852616915108071))
  · change (7 : ZMod 119852616915108071) ^ 119852616915108070 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 59926308457554035) 1 primality_2 ?_ ?_
    · change (7 : ZMod 119852616915108071) ^ 59926308457554035 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 11985261691510807) 1 primality_5 ?_ ?_
    · change (7 : ZMod 119852616915108071) ^ 23970523383021614 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7) (rest := 1712180241644401) 1 primality_7 ?_ ?_
    · change (7 : ZMod 119852616915108071) ^ 17121802416444010 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1712180241644401) (rest := 1) 1 primality_1712180241644401 ?_ ?_
    · change (7 : ZMod 119852616915108071) ^ 70 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_90400396052397050989 : Nat.Prime 90400396052397050989 := by
  apply prime_of_witness (a := (6 : ZMod 90400396052397050989))
  · change (6 : ZMod 90400396052397050989) ^ 90400396052397050988 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 22600099013099262747) 2 primality_2 ?_ ?_
    · change (6 : ZMod 90400396052397050989) ^ 45200198026198525494 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 3) (rest := 7533366337699754249) 1 primality_3 ?_ ?_
    · change (6 : ZMod 90400396052397050989) ^ 30133465350799016996 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 22205933) (rest := 339250160653) 1 primality_22205933 ?_ ?_
    · change (6 : ZMod 90400396052397050989) ^ 4071001927836 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 339250160653) (rest := 1) 1 primality_339250160653 ?_ ?_
    · change (6 : ZMod 90400396052397050989) ^ 266471196 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_134877390910176400075589 : Nat.Prime 134877390910176400075589 := by
  apply prime_of_witness (a := (2 : ZMod 134877390910176400075589))
  · change (2 : ZMod 134877390910176400075589) ^ 134877390910176400075588 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 33719347727544100018897) 2 primality_2 ?_ ?_
    · change (2 : ZMod 134877390910176400075589) ^ 67438695455088200037794 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 373) (rest := 90400396052397050989) 1 primality_373 ?_ ?_
    · change (2 : ZMod 134877390910176400075589) ^ 361601584209588203956 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 90400396052397050989) (rest := 1) 1 primality_90400396052397050989 ?_ ?_
    · change (2 : ZMod 134877390910176400075589) ^ 1492 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_231218384417445257272439 : Nat.Prime 231218384417445257272439 := by
  apply prime_of_witness (a := (47 : ZMod 231218384417445257272439))
  · change (47 : ZMod 231218384417445257272439) ^ 231218384417445257272438 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 115609192208722628636219) 1 primality_2 ?_ ?_
    · change (47 : ZMod 231218384417445257272439) ^ 115609192208722628636219 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 43237) (rest := 2673848606719305887) 1 primality_43237 ?_ ?_
    · change (47 : ZMod 231218384417445257272439) ^ 5347697213438611774 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 340863949) (rest := 7844327963) 1 primality_340863949 ?_ ?_
    · change (47 : ZMod 231218384417445257272439) ^ 678330416272462 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 7844327963) (rest := 1) 1 primality_7844327963 ?_ ?_
    · change (47 : ZMod 231218384417445257272439) ^ 29475869125826 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_269754781820352800151179 : Nat.Prime 269754781820352800151179 := by
  apply prime_of_witness (a := (2 : ZMod 269754781820352800151179))
  · change (2 : ZMod 269754781820352800151179) ^ 269754781820352800151178 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 134877390910176400075589) 1 primality_2 ?_ ?_
    · change (2 : ZMod 269754781820352800151179) ^ 134877390910176400075589 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 134877390910176400075589) (rest := 1) 1 primality_134877390910176400075589 ?_ ?_
    · change (2 : ZMod 269754781820352800151179) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_462436768834890514544879 : Nat.Prime 462436768834890514544879 := by
  apply prime_of_witness (a := (43 : ZMod 462436768834890514544879))
  · change (43 : ZMod 462436768834890514544879) ^ 462436768834890514544878 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 231218384417445257272439) 1 primality_2 ?_ ?_
    · change (43 : ZMod 462436768834890514544879) ^ 231218384417445257272439 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 231218384417445257272439) (rest := 1) 1 primality_231218384417445257272439 ?_ ?_
    · change (43 : ZMod 462436768834890514544879) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_539509563640705600302359 : Nat.Prime 539509563640705600302359 := by
  apply prime_of_witness (a := (47 : ZMod 539509563640705600302359))
  · change (47 : ZMod 539509563640705600302359) ^ 539509563640705600302358 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 269754781820352800151179) 1 primality_2 ?_ ?_
    · change (47 : ZMod 539509563640705600302359) ^ 269754781820352800151179 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 269754781820352800151179) (rest := 1) 1 primality_269754781820352800151179 ?_ ?_
    · change (47 : ZMod 539509563640705600302359) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_647411476368846720362831 : Nat.Prime 647411476368846720362831 := by
  apply prime_of_witness (a := (53 : ZMod 647411476368846720362831))
  · change (53 : ZMod 647411476368846720362831) ^ 647411476368846720362830 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 323705738184423360181415) 1 primality_2 ?_ ?_
    · change (53 : ZMod 647411476368846720362831) ^ 323705738184423360181415 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 5) (rest := 64741147636884672036283) 1 primality_5 ?_ ?_
    · change (53 : ZMod 647411476368846720362831) ^ 129482295273769344072566 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 540173) (rest := 119852616915108071) 1 primality_540173 ?_ ?_
    · change (53 : ZMod 647411476368846720362831) ^ 1198526169151080710 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 119852616915108071) (rest := 1) 1 primality_119852616915108071 ?_ ?_
    · change (53 : ZMod 647411476368846720362831) ^ 5401730 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_809264345461058400453539 : Nat.Prime 809264345461058400453539 := by
  apply prime_of_witness (a := (2 : ZMod 809264345461058400453539))
  · change (2 : ZMod 809264345461058400453539) ^ 809264345461058400453538 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 404632172730529200226769) 1 primality_2 ?_ ?_
    · change (2 : ZMod 809264345461058400453539) ^ 404632172730529200226769 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 13763737853) (rest := 29398421929573) 1 primality_13763737853 ?_ ?_
    · change (2 : ZMod 809264345461058400453539) ^ 58796843859146 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 29398421929573) (rest := 1) 1 primality_29398421929573 ?_ ?_
    · change (2 : ZMod 809264345461058400453539) ^ 27527475706 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1079019127281411200604719 : Nat.Prime 1079019127281411200604719 := by
  apply prime_of_witness (a := (43 : ZMod 1079019127281411200604719))
  · change (43 : ZMod 1079019127281411200604719) ^ 1079019127281411200604718 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 539509563640705600302359) 1 primality_2 ?_ ?_
    · change (43 : ZMod 1079019127281411200604719) ^ 539509563640705600302359 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 539509563640705600302359) (rest := 1) 1 primality_539509563640705600302359 ?_ ?_
    · change (43 : ZMod 1079019127281411200604719) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_1618528690922116800907079 : Nat.Prime 1618528690922116800907079 := by
  apply prime_of_witness (a := (43 : ZMod 1618528690922116800907079))
  · change (43 : ZMod 1618528690922116800907079) ^ 1618528690922116800907078 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 809264345461058400453539) 1 primality_2 ?_ ?_
    · change (43 : ZMod 1618528690922116800907079) ^ 809264345461058400453539 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 809264345461058400453539) (rest := 1) 1 primality_809264345461058400453539 ?_ ?_
    · change (43 : ZMod 1618528690922116800907079) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem primality_3237057381844233601814159 : Nat.Prime 3237057381844233601814159 := by
  apply prime_of_witness (a := (43 : ZMod 3237057381844233601814159))
  · change (43 : ZMod 3237057381844233601814159) ^ 3237057381844233601814158 = 1
    reduce_mod_char
  · refine LucasFactors.mul (q := 2) (rest := 1618528690922116800907079) 1 primality_2 ?_ ?_
    · change (43 : ZMod 3237057381844233601814159) ^ 1618528690922116800907079 ≠ 1
      reduce_mod_char
      decide
    refine LucasFactors.mul (q := 1618528690922116800907079) (rest := 1) 1 primality_1618528690922116800907079 ?_ ?_
    · change (43 : ZMod 3237057381844233601814159) ^ 2 ≠ 1
      reduce_mod_char
      decide
    exact LucasFactors.one

private theorem count_prime_power_mul {p e m c : ℕ} (hp : p.Prime)
    (hm : (p ^ e).Coprime m) (hc : σ 0 m = c) :
    σ 0 (p ^ e * m) = (e + 1) * c := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, hc]

abbrev nearMiss : ℕ := 3237057381844233601814160

theorem offset_1 : σ 0 (nearMiss - 1) = 2 := by
  apply count_prime_power_mul (p := 3237057381844233601814159) (e := 1) (m := 1) (c := 1) primality_3237057381844233601814159 (by decide)
  simp

theorem offset_2 : σ 0 (nearMiss - 2) = 4 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 1618528690922116800907079) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 1618528690922116800907079) (e := 1) (m := 1) (c := 1) primality_1618528690922116800907079 (by decide)
  simp

theorem offset_3 : σ 0 (nearMiss - 3) = 4 := by
  apply count_prime_power_mul (p := 3) (e := 1) (m := 1079019127281411200604719) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 1079019127281411200604719) (e := 1) (m := 1) (c := 1) primality_1079019127281411200604719 (by decide)
  simp

theorem offset_4 : σ 0 (nearMiss - 4) = 6 := by
  apply count_prime_power_mul (p := 2) (e := 2) (m := 809264345461058400453539) (c := 2) primality_2 (by decide)
  apply count_prime_power_mul (p := 809264345461058400453539) (e := 1) (m := 1) (c := 1) primality_809264345461058400453539 (by decide)
  simp

theorem offset_5 : σ 0 (nearMiss - 5) = 4 := by
  apply count_prime_power_mul (p := 5) (e := 1) (m := 647411476368846720362831) (c := 2) primality_5 (by decide)
  apply count_prime_power_mul (p := 647411476368846720362831) (e := 1) (m := 1) (c := 1) primality_647411476368846720362831 (by decide)
  simp

theorem offset_6 : σ 0 (nearMiss - 6) = 8 := by
  apply count_prime_power_mul (p := 2) (e := 1) (m := 1618528690922116800907077) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 3) (e := 1) (m := 539509563640705600302359) (c := 2) primality_3 (by decide)
  apply count_prime_power_mul (p := 539509563640705600302359) (e := 1) (m := 1) (c := 1) primality_539509563640705600302359 (by decide)
  simp

theorem offset_7 : σ 0 (nearMiss - 7) = 4 := by
  apply count_prime_power_mul (p := 7) (e := 1) (m := 462436768834890514544879) (c := 2) primality_7 (by decide)
  apply count_prime_power_mul (p := 462436768834890514544879) (e := 1) (m := 1) (c := 1) primality_462436768834890514544879 (by decide)
  simp

theorem offset_8 : σ 0 (nearMiss - 8) = 16 := by
  apply count_prime_power_mul (p := 2) (e := 3) (m := 404632172730529200226769) (c := 4) primality_2 (by decide)
  apply count_prime_power_mul (p := 13763737853) (e := 1) (m := 29398421929573) (c := 2) primality_13763737853 (by decide)
  apply count_prime_power_mul (p := 29398421929573) (e := 1) (m := 1) (c := 1) primality_29398421929573 (by decide)
  simp

theorem seven_pass : ∀ k : ℕ, 1 ≤ k → k < 8 → σ 0 (nearMiss - k) ≤ k + 2 := by
  intro k h₁ h₈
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

theorem first_failure_at_eight :
    (∀ k : ℕ, 1 ≤ k → k < 8 → σ 0 (nearMiss - k) ≤ k + 2) ∧
    8 + 2 < σ 0 (nearMiss - 8) := by
  refine ⟨seven_pass, ?_⟩
  rw [offset_8]
  decide

#print axioms seven_pass
#print axioms first_failure_at_eight
end W49.Erdos647SevenPass
