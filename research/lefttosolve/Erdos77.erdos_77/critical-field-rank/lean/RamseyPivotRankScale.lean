module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section

namespace Erdos77MatrixPivots

theorem simplify_pivot_order (N r k : Nat) (bound : N≤r+k*2^r) : N≤(k+1)*2^r := by
  have self : r≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- A Ramsey host on the first-moment size scale has a nearly k/2
exponential-bit lower bound on the rank of every exact completion. -/
theorem first_moment_rank_lower (N r k : Nat) (kp : 0<k) (order : 2^((k-2)/2)≤N)
    (bound : N≤r+k*2^r) : (k-2)/2≤r+(k.log2+1) := by
  have base : k<2^(k.log2+1) := (Nat.log2_lt (Nat.ne_of_gt kp)).mp (Nat.lt_succ_self _)
  have lift := Nat.mul_le_mul_right (2^r) base
  have total := Nat.le_trans order (Nat.le_trans (simplify_pivot_order N r k bound) lift)
  rw [← Nat.pow_add] at total
  have bits := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp total
  simpa only [Nat.add_comm r (k.log2+1)] using bits

end Erdos77MatrixPivots

#print axioms Erdos77MatrixPivots.simplify_pivot_order
#print axioms Erdos77MatrixPivots.first_moment_rank_lower
