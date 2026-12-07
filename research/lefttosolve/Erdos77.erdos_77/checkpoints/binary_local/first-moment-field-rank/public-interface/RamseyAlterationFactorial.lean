module
prelude
public import RamseyFactorialCubic
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77RamseyEntropy

/-- Multiplication by (11/4)^2 at each step costs less than the factor 8
on the right-hand side.  The first valid index is 13. -/
theorem alteration_factorial_gap (k : Nat) (hk : 13≤k) :
    4*((k+1)^k)^2≤8^(k-1)*(factorial k)^2 := by
  let p := fun n : Nat => 4*((n+1)^n)^2≤8^(n-1)*(factorial n)^2
  have base : p 13 := by decide +kernel
  have step (n : Nat) (hn : 13≤n) (h : p n) : p (n+1) := by
    change 4*((n+1)^n)^2≤8^(n-1)*(factorial n)^2 at h
    change 4*(((n+1)+1)^(n+1))^2≤8^((n+1)-1)*(factorial (n+1))^2
    have c := one_plus_reciprocal (n+1)
    have d := Nat.mul_le_mul c c
    have d' : 16*(((n+1)+1)^(n+1))^2≤121*((n+1)^(n+1))^2 := by
      simpa only [Nat.pow_two, show 16=4*4 from rfl, show 121=11*11 from rfl,
        Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using d
    have idx : (n-1)+1=n := by omega
    have e : 8^n=8^(n-1)*8 := by
      calc
        _ = 8^((n-1)+1) := congrArg (fun x : Nat => 8^x) idx.symm
        _ = _ := Nat.pow_succ _ _
    apply Nat.le_of_mul_le_mul_left (c:=16) (a:=4*(((n+1)+1)^(n+1))^2)
    · calc
        _ = 4*(16*(((n+1)+1)^(n+1))^2) := by ac_rfl
        _ ≤ 4*(121*((n+1)^(n+1))^2) := Nat.mul_le_mul_left 4 d'
        _ = 121*((4*((n+1)^n)^2)*(n+1)^2) := by
          rw [Nat.pow_succ (n+1) n,Nat.mul_pow]
          ac_rfl
        _ ≤ 121*((8^(n-1)*(factorial n)^2)*(n+1)^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
        _ ≤ (16*8)*((8^(n-1)*(factorial n)^2)*(n+1)^2) :=
          Nat.mul_le_mul_right _ (by decide : 121≤16*8)
        _ = _ := by
          rw [show n+1-1=n by omega,e,factorial,Nat.mul_pow]
          ac_rfl
    · decide
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => exact base
  | succ j ih => exact step (13+j) (by omega) (ih (by omega))

end Erdos77RamseyEntropy

#print axioms Erdos77RamseyEntropy.alteration_factorial_gap
