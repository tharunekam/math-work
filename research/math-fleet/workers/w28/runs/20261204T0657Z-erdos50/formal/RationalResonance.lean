import Std

/-! Exact algebra for the rational-resonance stress test. This file does not assert
    a result about the totient distribution or infinitely many prime extensions. -/

namespace MathFleet.W28

/-- A two-factor update of the rational defect, written without division. The
    number-theoretic interpretation requires fresh prime factors and is separate. -/
theorem two_factor_rational_defect (a b m phi p q : Int) :
    let L := b * phi
    let k := L - a * m
    let child := L * (p - 1) * (q - 1) - a * m * p * q
    (k * p - L) * (k * q - L) = a * m * L + k * child := by
  dsimp
  grind

/-- Starting from defect one, a factor pair of `L*(L-1)+1` yields another
    defect-one expression. Primality of the proposed new factors is not assumed
    here or inferred from this algebraic statement. -/
theorem defect_one_two_factor (a m L v w : Int)
    (parent : L - a * m = 1) (split : v * w = L * (L - 1) + 1) :
    L * (L + v - 1) * (L + w - 1) - a * m * (L + v) * (L + w) = 1 := by
  have identity := two_factor_rational_defect a 1 m L (L + v) (L + w)
  dsimp at identity
  grind

/-- The finite numerical obstruction at x=3/4. The inequality on the two
    effective targets implies the log-weight amplification is larger than 97/3.
    This statement is only the exact rational arithmetic needed for that inference. -/
theorem three_quarters_resonance_arithmetic :
    let m : Rat := 5 * 17 * 353
    let phi : Rat := 4 * 16 * 352
    let p : Rat := 929
    let k := 4 * phi - 3 * m
    let child := 4 * phi * (p - 1) - 3 * m * p
    let A := 4 * phi / k
    let B := 4 * phi * (p - 1) / child
    m = 30005 ∧ phi = 22528 ∧ k = 97 ∧ child = 1 ∧
    A = 90112/97 ∧ p - A = 1/97 ∧ B = 83623936 ∧
    1 < A ∧ p < B ∧ B < A^3 := by decide +kernel

end MathFleet.W28
