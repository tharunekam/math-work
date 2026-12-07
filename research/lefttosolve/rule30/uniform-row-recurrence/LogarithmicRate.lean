prelude
import GapPopulation

namespace Rule30GapBudget

/-- The finite census threshold is at most 16(s+1)4^s. This bound preserves
the leading coefficient two in its binary logarithm. -/
theorem threshold_bound (s : Nat) : threshold s≤16*(s+1)*4^s := by
  let P:Nat:=2^s
  have positive : 0<P := Nat.pow_pos (by decide : 0<(2:Nat))
  have width:=Nat.mul_le_mul_left s (show 2*(P+1)≤4*P by omega)
  have first : reach s+2≤s*(4*P)+4*P := by
    change s*(2*(P+1))+2+2≤_
    omega
  have scaled:=Nat.mul_le_mul_right (4*P) first
  change (reach s+2)*(4*P)≤16*(s+1)*4^s
  have two : (4:Nat)^s=P*P := by
    change (2*2:Nat)^s=(2:Nat)^s*2^s
    exact Nat.mul_pow _ _ _
  rw [two]
  apply Nat.le_trans scaled
  rw [←Nat.succ_mul]
  have eq : (s+1)*(4*P)*(4*P)=(4*4)*(s+1)*(P*P) := by ac_rfl
  exact Nat.le_of_eq eq

end Rule30GapBudget
#print axioms Rule30GapBudget.threshold_bound
