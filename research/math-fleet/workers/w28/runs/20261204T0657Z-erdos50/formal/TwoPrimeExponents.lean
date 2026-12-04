import Std

/-! Numerical exponents and logarithmic induction for the two-prime construction.
    This file makes no assertion about the existence of a prime in any interval. -/

namespace MathFleet.W28

/-- Exact rational arithmetic, including an admissible common epsilon for the two bad-gap terms. -/
theorem two_prime_exponent_identities :
    let u : Rat := 4 / 7
    let v : Rat := 11 / 25
    let beta := 2 - u
    let spacing := 2 - 2*u
    let count := beta * (5/4 - 2*v)
    let length := beta * (5/4 - v) - spacing
    let kappa := beta * (2-v)
    let lambda := 1 + beta
    u - 17/30 = 1/210 ∧ beta = 10/7 ∧ spacing = 6/7 ∧
    count = 37/70 ∧ length = 3/10 ∧ count + beta * (1/100) < u ∧
    length + beta * (1/100) < u ∧ kappa = 78/35 ∧ lambda = 17/7 ∧
    beta < kappa ∧ (kappa-1)/lambda = 43/85 ∧ lambda/(kappa-1) = 85/43 := by decide +kernel

section LogarithmicRecurrence

open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- The weighted difference `43 Y - 85 X` has one-step increment at most `43 e + 85 c`.
    The hypotheses are the denominator-cleared logarithmic size and approximation inequalities.
    `c` absorbs the lower-bound constant for the new target, `e` the upper bound for the new denominator. -/
theorem two_prime_log_step (X X' Y Y' c e : R)
    (target : 78 * X ≤ 35 * (X' + c)) (size : 7 * Y' ≤ 7 * (Y + e) + 17 * X) :
    43 * Y' - 85 * X' ≤ 43 * Y - 85 * X + (43 * e + 85 * c) := by
  grind

/-- A finite iteration with additive logarithmic losses. It does not assume the initial
    denominator is one. The sequence `err` accounts for nonuniform losses across steps. -/
theorem two_prime_log_iteration (X Y c e err : Nat → R) (k : Nat)
    (target : ∀ j, j < k → 78 * X j ≤ 35 * (X (j+1) + c j))
    (size : ∀ j, j < k → 7 * Y (j+1) ≤ 7 * (Y j + e j) + 17 * X j)
    (account : ∀ j, j < k → err j + (43 * e j + 85 * c j) ≤ err (j+1)) :
    43 * Y k - 85 * X k - err k ≤ 43 * Y 0 - 85 * X 0 - err 0 := by
  induction k with
  | zero => exact IsPreorder.le_refl _
  | succ k ih =>
    have earlier := ih (fun j hj => target j (by omega)) (fun j hj => size j (by omega))
      (fun j hj => account j (by omega))
    have one := two_prime_log_step (X k) (X (k+1)) (Y k) (Y (k+1)) (c k) (e k)
      (target k (by omega)) (size k (by omega))
    have cost := account k (by omega)
    grind

/-- Turn the additive-error budget into the target estimate for an exponent `g / d`.
    For `85*g < 43*d` its slack is positive. If the accumulated additive cost is
    `o(X)`, the last hypothesis then holds eventually. -/
theorem two_prime_absorb_slack (X Y cost g d : R) (hg : 0 ≤ g)
    (bound : 43 * Y ≤ 85 * X + cost) (absorb : g * cost ≤ (43 * d - 85 * g) * X) :
    g * Y ≤ d * X := by
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left bound hg
  grind

/-- If `s > 85/43` choose the midpoint between `1/s` and `43/85`. The conclusion
    verifies both strict inequalities without dividing in the underlying ring. -/
theorem affine_remainder_exponent_window (s : R) (positive : 0 < s) (above : 85 < 43*s) :
    let g := 43 * s + 85
    let d := 170 * s
    0 < g ∧ 0 < d ∧ 85 * g < 43 * d ∧ d < s * g := by
  have product := OrderedRing.mul_lt_mul_of_pos_left above positive
  grind

end LogarithmicRecurrence
end MathFleet.W28
