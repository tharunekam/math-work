import W51ForcedRunJump

/-! Determine the exact binary width of each complete black-run output,
including the exceptional zero high input. -/
namespace W51.ForcedRunWidth

open W51.ForcedRunJump

def Shell (q k : Nat) : Prop := 2^k≤q ∧ q<2^(k+1)

theorem high_shell (d q k : Nat) (input : Shell q k) : Shell (high d q) (k+2) := by
  obtain ⟨below,above⟩ := input
  have b : edgeBit d≤1 := by unfold edgeBit; split <;> decide
  have qLow : q<2^(k+2) := by rw [Nat.pow_succ]; omega
  have aLow : 2*q+edgeBit d<2^(k+2) := by rw [Nat.pow_succ]; omega
  have bLo : 2^(k+2)≤4*q+3*edgeBit d := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have bHi : 4*q+3*edgeBit d<2^(k+2+1) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have qHi : q<2^(k+2+1) := by rw [Nat.pow_succ]; omega
  have aHi : 2*q+edgeBit d<2^(k+2+1) := by rw [Nat.pow_succ]; omega
  have observed : (high d q).testBit (k+2)=true := by
    rw [high,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_lt_two_pow qLow,
      Nat.testBit_lt_two_pow aLow,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt bLo bHi]
  constructor
  · by_cases small : high d q<2^(k+2)
    · rw [Nat.testBit_lt_two_pow small] at observed
      contradiction
    · omega
  · exact Nat.xor_lt_two_pow qHi (Nat.or_lt_two_pow aHi bHi)

/-- A positive unconstrained part gains exactly two binary digits per
black update after rescaling. -/
theorem burst_shell (d q k : Nat) (input : Shell q k) : Shell (burst d q) (k+2*(d+1)) := by
  induction d generalizing q k with
  | zero => exact high_shell 0 q k input
  | succ d ih =>
    rw [show k+2*(d+1+1)=(k+2)+2*(d+1) by omega]
    exact ih _ _ (high_shell (d+1) q k input)

theorem zero_even (d : Nat) (even : d%2=0) : Shell (burst d 0) (2*d+1) := by
  cases d with
  | zero => change 2≤3 ∧ 3<4; decide
  | succ d =>
    have initial : high (d+1) 0=3 := by
      rw [high,edgeBit,if_pos even]
    have fit := burst_shell d 3 1 (by change 2≤3 ∧ 3<4; decide)
    change Shell (burst d (high (d+1) 0)) (2*(d+1)+1)
    rw [initial,show 2*(d+1)+1=1+2*(d+1) by omega]
    exact fit

theorem zero_odd (d : Nat) (odd : d%2≠0) : Shell (burst d 0) (2*d-1) := by
  cases d with
  | zero => exact False.elim (odd rfl)
  | succ d =>
    have initial : high (d+1) 0=0 := by
      rw [high,edgeBit,if_neg odd]
    change Shell (burst d (high (d+1) 0)) (2*(d+1)-1)
    rw [initial,show 2*(d+1)-1=2*d+1 by omega]
    exact zero_even d (by omega)

#print axioms high_shell
#print axioms burst_shell
#print axioms zero_even
#print axioms zero_odd
end W51.ForcedRunWidth
