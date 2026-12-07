import Mathlib
import FibonacciSharedObstructions

namespace SunA154258.CenterFactor
open A154258.SharedRank

/-- For a sufficiently large prime center, a return forces a prime divisor of this Lucas number. -/
theorem lucas_of_return {m s a : ℕ} (hm : m.Prime) (pos : 0 < a)
    (height : Nat.fib (2 * a) < m) (same : Nat.fib (s + 4 * a) ≡ Nat.fib s [MOD m]) :
    m ∣ lucas (s + 2 * a) := by
  rw [even_difference] at same
  have mod : Nat.fib (2 * a) * lucas (s + 2 * a) ≡ 0 [MOD m] := by
    apply Nat.ModEq.add_left_cancel' (Nat.fib s)
    simpa only [Nat.add_zero] using same
  rcases hm.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp mod) with small | large
  · have le := Nat.le_of_dvd (Nat.fib_pos.mpr (by omega)) small
    omega
  · exact large

/-- Across all positive advances divisible by four and below this height, at most one
ordinary Fibonacci value returns to its seed residue modulo the prime square root. -/
theorem at_most_one_return {m s a b : ℕ} (hm : m.Prime) (pos : 0 < a) (lt : a < b)
    (height : Nat.fib (4 * b) < m) :
    ¬ (Nat.fib (s + 4 * a) ≡ Nat.fib s [MOD m] ∧ Nat.fib (s + 4 * b) ≡ Nat.fib s [MOD m]) := by
  rintro ⟨first,second⟩
  have smallA : Nat.fib (2 * a) < m := lt_of_le_of_lt (Nat.fib_mono (by omega)) height
  have smallB : Nat.fib (2 * b) < m := lt_of_le_of_lt (Nat.fib_mono (by omega)) height
  have la := lucas_of_return (s := s) hm pos smallA first
  have lb := lucas_of_return (s := s) hm (by omega : 0 < b) smallB second
  have da : m ∣ Nat.fib (2 * (s + 2 * a)) := by
    rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right la _
  have db : m ∣ Nat.fib (2 * (s + 2 * b)) := by
    rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right lb _
  let A := 2 * (s + 2 * a)
  let B := 2 * (s + 2 * b)
  change m ∣ Nat.fib A at da
  change m ∣ Nat.fib B at db
  have both := Nat.dvd_gcd da db
  rw [← Nat.fib_gcd] at both
  have idiv : Nat.gcd A B ∣ B - A := Nat.dvd_sub (Nat.gcd_dvd_right A B) (Nat.gcd_dvd_left A B)
  have bad := both.trans (Nat.fib_dvd _ _ idiv)
  have bd : B - A ≤ 4 * b := by dsimp [A,B]; omega
  have positive : 0 < B - A := by dsimp [A,B]; omega
  exact (Nat.not_le_of_gt (lt_of_le_of_lt (Nat.fib_mono bd) height))
    (Nat.le_of_dvd (Nat.fib_pos.mpr positive) bad)

def shiftedResidual (m s a : ℕ) := m * m + Nat.fib s - Nat.fib (s + 4 * a)

private theorem return_of_divisibility {m s a : ℕ}
    (cap : Nat.fib (s + 4 * a) ≤ m * m + Nat.fib s) (dvd : m ∣ shiftedResidual m s a) :
    Nat.fib (s + 4 * a) ≡ Nat.fib s [MOD m] := by
  have sum : shiftedResidual m s a + Nat.fib (s + 4 * a) = m * m + Nat.fib s :=
    Nat.sub_add_cancel cap
  apply Nat.ModEq.add_left_cancel (Nat.modEq_zero_iff_dvd.mpr dvd)
  rw [sum]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m m)).add (Nat.ModEq.refl _)

/-- For n=m²+F_s+F_t² the same fixed t cancels when testing the shifted residual. -/
theorem no_two_center_factors {m s a b : ℕ} (hm : m.Prime) (pos : 0 < a) (lt : a < b)
    (height : Nat.fib (4 * b) < m) (cap : Nat.fib (s + 4 * b) ≤ m * m + Nat.fib s) :
    ¬ (m ∣ shiftedResidual m s a ∧ m ∣ shiftedResidual m s b) := by
  rintro ⟨ra,rb⟩
  have firstCap : Nat.fib (s + 4 * a) ≤ m * m + Nat.fib s :=
    le_trans (Nat.fib_mono (by omega)) cap
  exact at_most_one_return hm pos lt height
    ⟨return_of_divisibility firstCap ra,return_of_divisibility cap rb⟩

/-- Every prime larger than the Fibonacci span divides at most two residuals along one
progression, regardless of the input's residue. A putative triple would return twice
to the first Fibonacci value. -/
theorem no_triple_class {p s a b c : ℕ} (hp : p.Prime) (ab : a < b) (bc : b < c)
    (height : Nat.fib (4 * (c - a)) < p) :
    ¬ (Nat.fib (s + 4 * b) ≡ Nat.fib (s + 4 * a) [MOD p] ∧
       Nat.fib (s + 4 * c) ≡ Nat.fib (s + 4 * a) [MOD p]) := by
  have nb : 0 < b - a := by omega
  have nc : b - a < c - a := by omega
  have h := at_most_one_return (s := s + 4 * a) hp nb nc height
  simpa only [show s + 4 * a + 4 * (b - a) = s + 4 * b by omega,
    show s + 4 * a + 4 * (c - a) = s + 4 * c by omega] using h

#print axioms no_triple_class
#print axioms no_two_center_factors
#print axioms at_most_one_return
end SunA154258.CenterFactor
