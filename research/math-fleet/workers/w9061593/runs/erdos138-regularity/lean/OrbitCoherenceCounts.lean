import Init

namespace E138Regularity.Higher

/-- If a corner average reaches 1/Q, rectangles with four different
shifts and value greater than 1/(2Q) have density at least 3/(8Q),
provided p ≥ 32Q. The mass assumption is the cleared bound obtained by
charging the at most four choices of a degenerate final coordinate. -/
theorem many_coherent_rectangles {p Q good : Nat} (reserve : 32*Q ≤ p)
    (mass : p^4 ≤ 2*Q*good + 8*Q*p^3) : 3*p^4 ≤ 8*Q*good := by
  have a := Nat.mul_le_mul_right (p^3) reserve
  have p4 : p*p^3 = p^4 := by rw [Nat.pow_succ p 3, Nat.mul_comm]
  rw [p4] at a
  have deg : 4*(8*Q*p^3) ≤ p^4 := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact a
  have coeff : 8*Q*good = 4*(2*Q*good) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [coeff]
  omega

end E138Regularity.Higher
