module
prelude
public import RamseyAlterationFactorial
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- The alteration allows one discarded vertex per bad k-set. Compared to
the zero-bad-set first moment it recovers a full binary digit at odd k. -/
theorem alteration_budget (t k f c E : Nat) (scale : 2*t+3≤k)
    (pos : 0<f) (count : f*c≤((k+1)*2^t)^k)
    (gap : 4*((k+1)^k)^2≤8^(k-1)*f^2) (edges : E*2=k*(k-1)) :
    2*c≤2^t*2^E := by
  let A := 2^(t*k)
  have expansion : ((k+1)*2^t)^k=(k+1)^k*A := by
    rw [Nat.mul_pow]; dsimp only [A]; rw [Nat.pow_mul]
  rw [expansion] at count
  have positive : 0<f^2 := Nat.pow_pos pos
  have decomp : 2*(t*k)=(2*t)*(k-1)+2*t := calc
    _ = (2*t)*k := by ac_rfl
    _ = (2*t)*((k-1)+1) := congrArg (fun x => (2*t)*x) (show k=(k-1)+1 by omega)
    _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have exponents : 3*(k-1)+2*(t*k)≤2*t+k*(k-1) := by
    have h := Nat.mul_le_mul_right (k-1) scale
    rw [Nat.add_mul] at h
    omega
  have entropy : 8^(k-1)*A^2=2^(3*(k-1)+2*(t*k)) := by
    dsimp only [A]
    rw [show 8^(k-1)=2^(3*(k-1)) from (Nat.pow_mul 2 3 (k-1)).symm,
        ←Nat.pow_mul,←Nat.pow_add]
    congr 1
    rw [Nat.mul_comm (t*k) 2]
  have rhs : 2^(2*t+k*(k-1))=(2^t*2^E)^2 := by
    rw [←edges,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm t 2]
  have bound : f^2*(2*c)^2≤f^2*(2^t*2^E)^2 := calc
    _ = 4*((f*c)*(f*c)) := by simp only [Nat.pow_two]; ac_rfl
    _ ≤ 4*(((k+1)^k*A)*((k+1)^k*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul count count)
    _ = (4*((k+1)^k)^2)*A^2 := by simp only [Nat.pow_two]; ac_rfl
    _ ≤ (8^(k-1)*f^2)*A^2 := Nat.mul_le_mul_right _ gap
    _ = f^2*2^(3*(k-1)+2*(t*k)) := by rw [←entropy]; ac_rfl
    _ ≤ f^2*2^(2*t+k*(k-1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponents)
    _ = _ := by rw [rhs]
  have sq := Nat.le_of_mul_le_mul_left bound positive
  by_cases h : 2*c≤2^t*2^E
  · exact h
  · have rev : 2^t*2^E<2*c := by omega
    have impossible := Nat.pow_lt_pow_left rev (by decide : 2≠0)
    omega

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.alteration_budget
