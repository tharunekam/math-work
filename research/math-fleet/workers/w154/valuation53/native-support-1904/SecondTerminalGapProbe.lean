import Init

/-! After clearing the denominators in the path estimate, an obstruction at
rank k bounds the exponent of the second Mersenne terminal. -/

namespace SecondTerminalGap

private theorem compare_gap {scale denominator remaining value factor : Nat}
    (adequate : 8*denominator ≤ factor*(3*remaining))
    (gap : value*(3*remaining) < scale*(8*denominator)) :
    value < factor*scale := by
  apply Nat.lt_of_not_ge
  intro large
  have low := Nat.mul_le_mul_right (3*remaining) large
  have high := Nat.mul_le_mul_left scale adequate
  have reorder : factor*scale*(3*remaining) = scale*(factor*(3*remaining)) := by
    ac_rfl
  omega

/-- An obstruction at least two binary places below L gives the short interval. -/
theorem fine_gap {x k v : Nat} (hx : 4 ≤ x) (fine : 4*k ≤ x)
    (gap : v*(3*(x*x-1-k*x)) < (x*k)*(8*(x*x-1))) : v < 4*(x*k) := by
  apply compare_gap (gap := gap)
  have sq : 16 ≤ x*x := Nat.mul_le_mul hx hx
  have scaled : 4*(k*x) ≤ x*x := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right x fine
  omega

/-- The last possible obstructed place costs at most one more exponent. -/
theorem coarse_gap {x k v : Nat} (hx : 4 ≤ x) (fine : 2*k ≤ x)
    (gap : v*(3*(x*x-1-k*x)) < (x*k)*(8*(x*x-1))) : v < 8*(x*k) := by
  apply compare_gap (gap := gap)
  have sq : 16 ≤ x*x := Nat.mul_le_mul hx hx
  have scaled : 2*(k*x) ≤ x*x := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right x fine
  omega

/-- Read the strict factor-four inequality at the level of exponents. -/
theorem fine_exponent {L k v : Nat} (cap : 2^v < 4*(2^L*2^k)) :
    v ≤ L+k+1 := by
  apply Nat.le_of_not_gt
  intro large
  have lower : 2^(L+k+2) ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.pow_add] at lower
  change (2^L*2^k)*4 ≤ 2^v at lower
  omega

/-- Read the strict factor-eight inequality at the level of exponents. -/
theorem coarse_exponent {L k v : Nat} (cap : 2^v < 8*(2^L*2^k)) :
    v ≤ L+k+2 := by
  apply Nat.le_of_not_gt
  intro large
  have lower : 2^(L+k+3) ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.pow_add] at lower
  change (2^L*2^k)*8 ≤ 2^v at lower
  omega

end SecondTerminalGap

#print axioms SecondTerminalGap.fine_gap
#print axioms SecondTerminalGap.coarse_gap
#print axioms SecondTerminalGap.fine_exponent
#print axioms SecondTerminalGap.coarse_exponent
