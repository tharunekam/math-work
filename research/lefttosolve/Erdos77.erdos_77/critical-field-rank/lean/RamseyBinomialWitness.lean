module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Data.Nat.Mod
public import RamseyFactorialGap
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- With an explicit factorial estimate, the classical first moment closes
as soon as 2t+4≤k. The parameter c denotes the number of k-subsets. -/
theorem binomial_witness (t k f c E : Nat) (scale : 2*t+4≤k)
    (count : f*c≤(k*2^t)^k) (gap : 4*(k^k)^2<8^k*f^2) (edges : E*2=k*(k-1)) :
    2*c<2^E := by
  let A := 2^(t*k)
  have expansion : (k*2^t)^k=k^k*A := by rw [Nat.mul_pow]; dsimp only [A]; rw [Nat.pow_mul]
  rw [expansion] at count
  have entropy : 8^k*A^2=2^((2*t+3)*k) := by
    dsimp only [A]
    rw [show 8^k=2^(3*k) from (Nat.pow_mul 2 3 k).symm,
      ←Nat.pow_mul,←Nat.pow_add,Nat.add_mul]
    congr 1
    ac_rfl
  have nonzero : 0<A^2 := Nat.pow_pos (Nat.pow_pos (by decide : 0<2))
  have small : f^2*(2*c)^2<f^2*(2^E)^2 := calc
    _ = 4*((f*c)*(f*c)) := by simp only [Nat.pow_two]; ac_rfl
    _ ≤ 4*((k^k*A)*(k^k*A)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul count count)
    _ = (4*(k^k)^2)*A^2 := by simp only [Nat.pow_two]; ac_rfl
    _ < (8^k*f^2)*A^2 := Nat.mul_lt_mul_of_pos_right gap nonzero
    _ = f^2*2^((2*t+3)*k) := by rw [←entropy]; ac_rfl
    _ ≤ f^2*2^(k*(k-1)) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide : 0<2)
      rw [Nat.mul_comm k (k-1)]
      exact Nat.mul_le_mul_right k (by omega)
    _ = f^2*(2^E)^2 := by rw [←edges,Nat.pow_mul]
  have s := Nat.lt_of_mul_lt_mul_left small
  by_cases h : 2*c<2^E
  · exact h
  · have rev : 2^E≤2*c := by omega
    have impossible := Nat.pow_le_pow_left rev 2
    omega

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.binomial_witness
