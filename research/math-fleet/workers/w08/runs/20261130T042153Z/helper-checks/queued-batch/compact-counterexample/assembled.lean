import Mathlib

/-!
# A compact failed three-term window for Erdos 396

The endpoint is 9541773125.  Its base-17 digits, from high to low, are
1,6,4,5,4,0,0,0,1, so doubling produces no carry.  Kummer's finite filter
certifies the valuation without expanding the central binomial coefficient.

This is a research counterexample to a candidate's divisibility, not a
counterexample to the existential Erdos 396 conjecture.  The stronger
prime-power-size and selected-prime-payment properties are recorded separately
in compact_example.json; this file formally targets only the nondivisibility
core.  No compilation status is asserted by this source.
-/

open Finset

namespace Research.Erdos396.CompactCounterexample

/-- The compact endpoint has no base-17 carries when doubled. -/
theorem centralBinom_valuation_seventeen :
    (9541773125 : ℕ).centralBinom.factorization 17 = 0 := by
  have hp : Nat.Prime 17 := by norm_num
  have hb : Nat.log 17 (9541773125 + 9541773125) < 10 :=
    Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  have hcarry : (Finset.Ico 1 10).filter
      (fun i : ℕ => 17 ^ i ≤
        9541773125 % 17 ^ i + 9541773125 % 17 ^ i) = ∅ := by
    decide
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb, hcarry, Finset.card_empty]

/-- The offset-one term contains four powers of seventeen. -/
theorem power_four_dvd_offset :
    (17 : ℕ) ^ 4 ∣ 9541773125 - 1 := by
  refine ⟨114244, ?_⟩
  norm_num

/-- That prime power is a divisor of the complete three-term window. -/
theorem power_four_dvd_window :
    (17 : ℕ) ^ 4 ∣ (9541773125 : ℕ).descFactorial 3 := by
  have hterm : (9541773125 : ℕ) - 1 ∣
      (9541773125 : ℕ).descFactorial 3 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (Finset.mem_range.mpr (by decide : (1 : ℕ) < 3))
  exact power_four_dvd_offset.trans hterm

/-- The full descending window fails divisibility at seventeen. -/
theorem window_not_dvd_centralBinom :
    ¬ (9541773125 : ℕ).descFactorial 3 ∣
      (9541773125 : ℕ).centralBinom := by
  intro hdiv
  have hp : Nat.Prime 17 := by norm_num
  have hpow : (17 : ℕ) ^ 4 ∣ (9541773125 : ℕ).centralBinom :=
    power_four_dvd_window.trans hdiv
  have hval :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero 9541773125)).mp hpow
  rw [centralBinom_valuation_seventeen] at hval
  omega

end Research.Erdos396.CompactCounterexample


namespace Research.Erdos396.CompactCounterexample.Guards

theorem centralBinom_valuation_seventeen :
    (9541773125 : ℕ).centralBinom.factorization 17 = 0 :=
  _root_.Research.Erdos396.CompactCounterexample.centralBinom_valuation_seventeen

theorem power_four_dvd_offset :
    (17 : ℕ) ^ 4 ∣ 9541773125 - 1 :=
  _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_offset

theorem power_four_dvd_window :
    (17 : ℕ) ^ 4 ∣ (9541773125 : ℕ).descFactorial 3 :=
  _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_window

theorem window_not_dvd_centralBinom :
    ¬ (9541773125 : ℕ).descFactorial 3 ∣
      (9541773125 : ℕ).centralBinom :=
  _root_.Research.Erdos396.CompactCounterexample.window_not_dvd_centralBinom

end Research.Erdos396.CompactCounterexample.Guards


#print axioms _root_.Research.Erdos396.CompactCounterexample.centralBinom_valuation_seventeen
#print axioms _root_.Research.Erdos396.CompactCounterexample.Guards.centralBinom_valuation_seventeen
#print axioms _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_offset
#print axioms _root_.Research.Erdos396.CompactCounterexample.Guards.power_four_dvd_offset
#print axioms _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_window
#print axioms _root_.Research.Erdos396.CompactCounterexample.Guards.power_four_dvd_window
#print axioms _root_.Research.Erdos396.CompactCounterexample.window_not_dvd_centralBinom
#print axioms _root_.Research.Erdos396.CompactCounterexample.Guards.window_not_dvd_centralBinom
