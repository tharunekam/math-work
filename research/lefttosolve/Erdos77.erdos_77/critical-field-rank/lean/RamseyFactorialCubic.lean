module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Data.Nat.Mod
public import RamseyFactorialGap
public import RamseyCubicStep
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

private theorem cubic_majorant (n j : Nat) (h : j≤n) :
    (4*n^3)*(n+1)^j≤cubic n j*n^j := by
  induction j with
  | zero => simp [cubic]
  | succ j ih =>
    have hj := Nat.le_trans (Nat.le_succ j) h
    calc
      _ = (n+1)*((4*n^3)*(n+1)^j) := by rw [Nat.pow_succ (n+1) j]; ac_rfl
      _ ≤ (n+1)*(cubic n j*n^j) := Nat.mul_le_mul_left _ (ih hj)
      _ = ((n+1)*cubic n j)*n^j := (Nat.mul_assoc _ _ _).symm
      _ ≤ (n*cubic n (j+1))*n^j := Nat.mul_le_mul_right _ (cubic_step n j hj)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- An integer cubic majorant for the exponential-series estimate used
in Erdős's classical first moment. -/
theorem one_plus_reciprocal (n : Nat) : 4*(n+1)^n≤11*n^n := by
  cases n with
  | zero => decide
  | succ m =>
    let n:=m+1
    have e := cubic_diag n
    have h:=cubic_majorant n n (Nat.le_refl _)
    have scaled : n^3*(4*(n+1)^n)≤n^3*(11*n^n) := calc
      _ = (4*n^3)*(n+1)^n := by ac_rfl
      _ ≤ cubic n n*n^n := h
      _ = _ := by rw [e]; ac_rfl
    exact Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (Nat.succ_pos m))

theorem factorial_ratio (n : Nat) : 4^n*n^n≤11^n*factorial n := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ = (4^n*(4*(n+1)^n))*(n+1) := by rw [Nat.pow_succ,Nat.pow_succ]; ac_rfl
      _ ≤ (4^n*(11*n^n))*(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (one_plus_reciprocal n))
      _ = 11*(4^n*n^n)*(n+1) := by ac_rfl
      _ ≤ 11*(11^n*factorial n)*(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = _ := by rw [Nat.pow_succ,factorial]; ac_rfl

theorem absolute_factorial_gap (k : Nat) (h : 0<k) :
    4*(k^k)^2<8^k*(factorial k)^2 := by
  have pos : ∀ n,0<factorial n := by
    intro n
    induction n with
    | zero => decide
    | succ n h => exact Nat.mul_pos (Nat.succ_pos _) h
  exact factorial_gap k h _ (pos k) (fun _ => rfl) (fun _ => factorial_ratio k)

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.one_plus_reciprocal
#print axioms Erdos77RamseyEntropy.factorial_ratio
#print axioms Erdos77RamseyEntropy.absolute_factorial_gap

