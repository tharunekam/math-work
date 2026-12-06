import Init

/-! Numerical consequences of locating five hit slots of a six-divisor obstruction
inside a span of length at most the largest divisor n. -/
namespace SixDivisorWidth

/-- A row with `t+3` hits has span `(t+2)d` and admits at most `(t+4)d-1`
consecutive slots. Both inequalities are incompatible with span `≤ n` and
window width `≥ 2*n`. -/
theorem noThreeOrMoreHits (t d n W : Nat) (span : (t+2)*d ≤ n)
    (window : W+1 ≤ (t+4)*d) (wide : 2*n ≤ W) : False := by
  have scalar : t+4 ≤ 2*(t+2) := by omega
  have mul := Nat.mul_le_mul_right d scalar
  rw [Nat.mul_assoc] at mul
  omega

/-- If m+1,...,m+W contains exactly two successive hits x,x+d of a positive
row, the preceding and following ones constrain the width. This signed
form also applies to translated hit positions with negative left endpoints. -/
theorem widthOfTwoHits (m w x d : Int) (previous : x-d ≤ m)
    (following : m+w < x+2*d) : w+1 ≤ 3*d := by omega

#print axioms noThreeOrMoreHits
#print axioms widthOfTwoHits
end SixDivisorWidth
