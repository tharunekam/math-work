module
prelude
public import QuarterRoundedScalar

@[expose] public section
namespace Erdos41.QuarterGeometricScalar
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1000000
/-- The finite price test uses rounded lower bounds whose combined numerator fits in a small number of machine words. -/
theorem quarter : 5*high<4*low := by
  let S := QuarterRoundedPowers.D^2
  have h : A^E*lowerZ ≤ S*Z := summed _ (fun d hd => by have := List.mem_range.mp hd;omega)
  have h2 := Nat.mul_le_mul h h
  have pos : 0 < (A^E)^2 := Nat.pow_pos (Nat.pow_pos (by decide : 0<A))
  have c0 := Nat.mul_lt_mul_of_pos_left lower_numeric pos
  rw [show high = A^(2*E)*remHigh by unfold high remHigh; ac_rfl]
  unfold low
  apply Nat.lt_of_mul_lt_mul_right (a:=S^2)
  have exp : A^(2*E) = (A^E)^2 := by rw [Nat.mul_comm 2 E,Nat.pow_mul]
  rw [exp]
  calc _ = (A^E)^2*(5*remHigh*S^2) := by ac_rfl
       _ < (A^E)^2*(4*(A^4-B^4)^4*lowerZ^2) := c0
       _ = (4*(A^4-B^4)^4)*((A^E*lowerZ)*(A^E*lowerZ)) := by rw [Nat.pow_two,Nat.pow_two];ac_rfl
       _ ≤ (4*(A^4-B^4)^4)*((S*Z)*(S*Z)) := Nat.mul_le_mul_left _ h2
       _ = _ := by rw [Nat.pow_two,Nat.pow_two];ac_rfl

end Erdos41.QuarterGeometricScalar
#print axioms Erdos41.QuarterGeometricScalar.safe_all
#print axioms Erdos41.QuarterGeometricScalar.safe_of_le
#print axioms Erdos41.QuarterGeometricScalar.quarter
