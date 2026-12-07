import Mathlib

namespace Fleet687.Rosser

/-- Outer to inner, the low-shell Bonferroni orders are 4,4,6,6,8,8,... -/
def lowRank (j : ℕ) : ℕ := 4+2*(j/2)

/-- Three times the remaining dyadic charge, with a parity correction. -/
def tailNumerator (j : ℕ) : ℕ := 28+12*(j/2)+4*(j%2)

def binaryCharge : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*binaryCharge n + lowRank n

theorem charge_step (j : ℕ) : 6*lowRank j+tailNumerator (j+1)=2*tailNumerator j := by
  unfold lowRank tailNumerator
  omega

theorem charge_identity (n : ℕ) : 6*binaryCharge n+tailNumerator n = 28*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [binaryCharge,Nat.pow_succ]
    have step := charge_step n
    omega

/-- In units of the outer exponent divided by 3, all the low shells plus
one extra low prime cost at most 31. -/
theorem charge_with_correction (n : ℕ) :
    6*binaryCharge n+3*2^n ≤ 31*2^n := by
  have h := charge_identity n
  omega

theorem five_halves_margin : 2*((1229+31)*1025+16384)<5*524288 := by decide

end Fleet687.Rosser

#print axioms Fleet687.Rosser.charge_step
#print axioms Fleet687.Rosser.charge_identity
#print axioms Fleet687.Rosser.charge_with_correction
#print axioms Fleet687.Rosser.five_halves_margin
