import Mathlib.Data.Nat.Fib.Basic
import SunExtremalLucas
import SunBelowDistanceUpper
import SunExtremeAboveGap

namespace SunA154258.ExtremalLucas

/-- Odd prime contributions allowed by A154258 for the displayed extremal input. -/
def Eligible (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ p + Nat.fib i + (Nat.fib j)^2 = 3889271798931

private theorem fib_value (k : ℕ) : Nat.fib k = FiniteUpper.value k :=
  FiniteUpper.agrees Nat.fib rfl rfl (fun _ => Nat.fib_add_two) k

private theorem eligible_of_indices {p i j : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    (hi : 1 < i) (hj : 1 < j)
    (par : FiniteUpper.value i % 2 = 1 ∨ FiniteUpper.value j % 2 = 1)
    (eq : p + FiniteUpper.value i + (FiniteUpper.value j)^2 = 3889271798931) : Eligible p := by
  refine ⟨hp, Nat.odd_iff.mpr odd, i, j, hi, hj, ?_, ?_⟩
  · rw [fib_value i, fib_value j]
    exact par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr
  · simpa only [fib_value] using eq

/-- The closest eligible prime below and above the square of 1972123, respectively.
The bounds quantify over every pair of Fibonacci indices. -/
theorem two_extrema :
    Eligible 3887434512859 ∧ Eligible 3889269173497 ∧
    (∀ p, Eligible p → p < 1972123^2 → p ≤ 3887434512859) ∧
    (∀ p, Eligible p → 1972123^2 < p → 3889269173497 ≤ p) := by
  refine ⟨eligible_of_indices (i := 46) (j := 16) prime_3887434512859 (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    eligible_of_indices (i := 25) (j := 17) prime_3889269173497 (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · rintro p ⟨prime, odd, i, j, hi, hj, par, sum⟩ below
    apply BelowDistance.below_upper p i j hi hj (Nat.odd_iff.mp odd) (Nat.prime_def.mp prime) _ _ below
    · simpa only [fib_value] using par.imp Nat.odd_iff.mp Nat.odd_iff.mp
    · simpa only [fib_value] using sum
  · rintro p ⟨_, _, i, j, hi, hj, par, sum⟩ above
    apply BelowDistance.above_lower p i j hi hj _ _ above
    · simpa only [fib_value] using par.imp Nat.odd_iff.mp Nat.odd_iff.mp
    · simpa only [fib_value] using sum

theorem square_distances :
    1972123^2 - 3887434512859 = 1834614270 ∧ 3889269173497 - 1972123^2 = 46368 := by
  decide +kernel

#print axioms two_extrema
#print axioms square_distances
end SunA154258.ExtremalLucas
