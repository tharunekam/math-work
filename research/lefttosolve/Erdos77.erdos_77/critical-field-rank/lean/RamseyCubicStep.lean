module
prelude
public import Init.ByCases
public import Init.Data.Nat.Lemmas
public import Init.Data.AC
public import Init.Omega

@[expose] public section

namespace Erdos77RamseyEntropy

def cubic (n j : Nat) := 4*n^3+4*j*n^2+2*j^2*n+j^3

theorem cubic_step (n j : Nat) (h : j≤n) :
    (n+1)*cubic n j≤n*cubic n (j+1) := by
  have third : j^3≤n*j^2 := by
    simpa only [Nat.pow_succ j 2,Nat.mul_comm] using Nat.mul_le_mul_right (j^2) h
  have eq : n*cubic n (j+1)+j^3 =
      (n+1)*cubic n j+n*j^2+2*n^2+3*n*j+n := by
    dsimp only [cubic]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.succ_mul,Nat.mul_succ,
      Nat.add_mul,Nat.mul_add,Nat.zero_mul,
      Nat.add_zero,Nat.zero_add]
    simp only [Nat.mul_comm,Nat.mul_left_comm]
    omega
  omega

theorem cubic_diag (n : Nat) : cubic n n=11*n^3 := by
  dsimp only [cubic]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.succ_mul,
    Nat.zero_mul,Nat.zero_add,
    Nat.add_mul]
  simp only [Nat.mul_comm]
  omega

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.cubic_step
#print axioms Erdos77RamseyEntropy.cubic_diag
