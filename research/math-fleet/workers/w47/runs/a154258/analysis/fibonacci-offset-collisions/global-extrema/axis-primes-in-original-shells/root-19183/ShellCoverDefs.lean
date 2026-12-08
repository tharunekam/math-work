import TwelveCommon
import ShellPrime04

namespace A154258.TwelvePrimes

def designated : Finset ℕ := {52129829,367987589,367986701,367929461,367976993,52137581,54282337,248175619,367987091,367987871,365438131,367995317}

def IsCover (budget : Finset ℕ) : Prop := ∀ i j : ℕ, 1 < i → 1 < j →
  (Nat.fib i%2=1 ∨ Nat.fib j%2=1) → m^2+Nat.fib i+Nat.fib j^2 < (m+1)^2 →
  ∃ p s t : ℕ, AtHit (m^2+Nat.fib i+Nat.fib j^2) p s t ∧
    (A154258.AxisObstruction.Axis (gap p) ∨ p∈budget)

theorem designated_card : designated.card=12 := by decide +kernel

end A154258.TwelvePrimes
