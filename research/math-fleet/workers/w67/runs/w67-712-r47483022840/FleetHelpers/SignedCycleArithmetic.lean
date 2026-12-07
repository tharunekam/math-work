prelude
import Init.Data.Int.Basic
import Init.Omega

namespace FleetHelpers.SignedCycleArithmetic

def sign (b : Bool) : Int := if b then 1 else -1

def alternating (a b c d : Bool) : Bool :=
  (a == d) && (b == c) && (a != b)

theorem alternating_signed_indicator (a b c d : Bool) :
    8 * (if alternating a b c d then (1 : Int) else 0) =
      1 + sign a * sign d + sign b * sign c -
        sign a * sign b - sign a * sign c - sign b * sign d - sign c * sign d +
        sign a * sign b * sign c * sign d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem four_cell_balance (a b c d : Int)
    (hr₀ : a + b = 0) (hr₁ : c + d = 0) (hc₀ : a + c = 0) :
    b = -a ∧ c = -a ∧ d = a := by
  omega

theorem four_cell_interval (a b c d n₀ n₁ n₂ n₃ t₀ t₁ t₂ t₃ : Int)
    (hr₀ : a + b = 0) (hr₁ : c + d = 0) (hc₀ : a + c = 0)
    (h₀ : 0 ≤ n₀ + a ∧ n₀ + a ≤ t₀)
    (h₁ : 0 ≤ n₁ + b ∧ n₁ + b ≤ t₁)
    (h₂ : 0 ≤ n₂ + c ∧ n₂ + c ≤ t₂)
    (h₃ : 0 ≤ n₃ + d ∧ n₃ + d ≤ t₃) :
    (-n₀ ≤ a ∧ a ≤ t₀ - n₀) ∧
    (n₁ - t₁ ≤ a ∧ a ≤ n₁) ∧
    (n₂ - t₂ ≤ a ∧ a ≤ n₂) ∧
    (-n₃ ≤ a ∧ a ≤ t₃ - n₃) := by
  omega

end FleetHelpers.SignedCycleArithmetic
