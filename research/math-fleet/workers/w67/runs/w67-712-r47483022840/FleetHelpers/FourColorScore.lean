import Mathlib.Tactic

namespace FleetHelpers.FourColorScore

def coefficient (m i : Nat) : ℝ := if m.testBit i then 1 else 0

def score (m : Nat) (a b c d : ℝ) : ℝ :=
  coefficient m 0 * (3*a^2*b) +
  coefficient m 1 * (3*a^2*c) +
  coefficient m 2 * (3*a^2*d) +
  coefficient m 3 * (3*a*b^2) +
  coefficient m 4 * (6*a*b*c) +
  coefficient m 5 * (6*a*b*d) +
  coefficient m 6 * (3*a*c^2) +
  coefficient m 7 * (6*a*c*d) +
  coefficient m 8 * (3*a*d^2) +
  coefficient m 9 * (3*b^2*c) +
  coefficient m 10 * (3*b^2*d) +
  coefficient m 11 * (3*b*c^2) +
  coefficient m 12 * (6*b*c*d) +
  coefficient m 13 * (3*b*d^2) +
  coefficient m 14 * (3*c^2*d) +
  coefficient m 15 * (3*c*d^2)

def SortedBound (m : Nat) : Prop :=
  ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → 0 ≤ d →
    9*score m a b c d ≤ 5*(a+b+c+d)^3

end FleetHelpers.FourColorScore
