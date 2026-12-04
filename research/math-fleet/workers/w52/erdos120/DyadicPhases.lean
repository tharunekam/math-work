import Init

/-! Arithmetic controlling the residues of the pattern 2^(-2^n) at resonant
scales. This module depends only on Lean's standard natural-number theory. -/
namespace Erdos120Research

/-- Beyond the first unmatched exponent the dyadic denominators grow at least
doubly exponentially in the number of remaining indices, uniformly in k. -/
theorem exponent_gap {k i : Nat} (h : k < 2^i) (j : Nat) :
    k + 2^j ≤ 2^(i+j) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero]
    omega
  | succ j ih =>
    change k + 2^j * 2 ≤ 2^(i+j) * 2
    omega

/-- At the resonant scale 2^k all earlier pattern coordinates reduce to
integers; this is the exact divisibility calculation before passing modulo one. -/
theorem integral_phase {k n : Nat} (h : 2^n ≤ k) :
    2^k = 2^(k - 2^n) * 2^(2^n) := by
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

/-- For an unmatched phase, its denominator is at least 2^(2^j). -/
theorem denominator_lower {k i : Nat} (hi : k < 2^i) (j : Nat) :
    2^(2^j) ≤ 2^(2^(i+j)-k) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h := exponent_gap hi j
  omega

end Erdos120Research

#print axioms Erdos120Research.exponent_gap
#print axioms Erdos120Research.integral_phase
#print axioms Erdos120Research.denominator_lower
