prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77Greedy

/-- A rational lower bound on the induced degree preserves the
predecessor clique threshold, including all integer roundoff. -/
theorem shrink (p q j L s t : Nat) (pq : p≤q)
    (localBound : p*s≤q*(t+L))
    (large : q^(j+1)*((j+1)*L)<p^(j+1)*s) :
    q^j*(j*L)<p^j*t := by
  have amplified := Nat.mul_le_mul_left (p^j) localBound
  have scaled : q*(q^j*((j+1)*L)) < q*(p^j*(t+L)) := by
    calc
      _ = q^(j+1)*((j+1)*L) := by rw [Nat.pow_succ]; ac_rfl
      _ < p^(j+1)*s := large
      _ = p^j*(p*s) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ p^j*(q*(t+L)) := amplified
      _ = _ := by ac_rfl
  have smaller := Nat.lt_of_mul_lt_mul_left scaled
  have powers : p^j≤q^j := Nat.pow_le_pow_left pq j
  have slack := Nat.mul_le_mul_right L powers
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add] at smaller
  omega

end Erdos77Greedy

#print axioms Erdos77Greedy.shrink
