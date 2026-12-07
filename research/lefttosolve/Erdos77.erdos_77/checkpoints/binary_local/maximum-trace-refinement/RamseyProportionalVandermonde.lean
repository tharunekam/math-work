import Mathlib.Data.Nat.Choose.Basic

namespace Erdos77PascalModel

private theorem scaled_comparison (A B p q M N : ℕ) (positive : 0<q)
    (identity : A*q=B*p) (ratio : M*p≤N*q) : M*A≤N*B := by
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    M*A*q = M*(A*q) := Nat.mul_assoc .. 
    _ = M*(B*p) := congrArg (M*·) identity
    _ = B*(M*p) := by ac_rfl
    _ ≤ B*(N*q) := Nat.mul_le_mul_left B ratio
    _ = N*B*q := by ac_rfl

/-- A uniform lower bound for the shifted Vandermonde coefficient,
including shifts that grow to half the central index. -/
theorem proportional_vandermonde (n s : ℕ) (size : 2*(s+1)≤n) :
    2*(2*n).choose n ≤ 3^(s+1)*(2*n-s).choose (n-(s+1)) := by
  induction s with
  | zero =>
    change 2*(2*n).choose n ≤ 3*(2*n).choose (n-1)
    have identity := Nat.choose_succ_right_eq (2*n) (n-1)
    rw [show n-1+1=n by omega,show 2*n-(n-1)=n+1 by omega] at identity
    exact scaled_comparison _ _ (n+1) n 2 3 (by omega) identity (by omega)
  | succ s ih =>
    have prev := ih (by omega)
    let a := 2*n-(s+1)
    let b := n-(s+2)
    have aeq : a+1=2*n-s := by dsimp [a]; omega
    have beq : b+1=n-(s+1) := by dsimp [b]; omega
    have identity := (Nat.add_one_mul_choose_eq a b).symm
    rw [Nat.mul_comm (a+1) (a.choose b)] at identity
    have down : (2*n-s).choose (n-(s+1)) ≤ 3*a.choose b := by
      rw [← aeq,← beq]
      simpa only [Nat.one_mul] using
        scaled_comparison _ _ (a+1) (b+1) 1 3 (by omega) identity
          (by dsimp [a,b]; omega)
    calc
      _ ≤ 3^(s+1)*(2*n-s).choose (n-(s+1)) := prev
      _ ≤ 3^(s+1)*(3*a.choose b) := Nat.mul_le_mul_left _ down
      _ = _ := by rw [pow_succ (3 : ℕ) (s+1),Nat.mul_assoc]

/-- Twice the diagonal coefficient is beaten by the shifted one after
applying the factor appearing in the fourfold-step profile. -/
theorem proportional_vandermonde_shift (n r : ℕ) (pos : 0<r) (size : 2*r≤n) :
    2*(2*n).choose n≤3^r*(2*n+1-r).choose (n-r) := by
  cases r with
  | zero => omega
  | succ s =>
    rw [show 2*n+1-(s+1)=2*n-s by omega]
    exact proportional_vandermonde n s size

end Erdos77PascalModel

#print axioms Erdos77PascalModel.proportional_vandermonde
#print axioms Erdos77PascalModel.proportional_vandermonde_shift
