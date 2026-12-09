module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.Omega
public import Init.Tactics
public import Init.RCases
public import Init.ByCases

@[expose] public section
namespace OddPowerSeedLift

/-- Lifting a divisor of x+1 to all positive odd powers requires only natural arithmetic. -/
theorem odd_pow (x t : Nat) : x+1 ∣ x^(2*t+1)+1 := by
  cases x with
  | zero => simp
  | succ z =>
    let x := z+1
    change x+1 ∣ x^(2*t+1)+1
    have positive : 0<x*x := Nat.mul_pos (by dsimp [x]; omega) (by dsimp [x]; omega)
    have square : x+1∣x*x-1 := by
      refine ⟨z,?_⟩
      dsimp [x]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    induction t with
    | zero => simp
    | succ t ih =>
      have h := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd ih (x*x)) square
      rw [Nat.mul_add, Nat.mul_one] at h
      have e : 2*(t+1)+1 = (2*t+1)+2 := by omega
      rw [e, Nat.pow_add, Nat.pow_two, Nat.mul_comm (x^(2*t+1))]
      rwa [show x*x*x^(2*t+1)+x*x-(x*x-1)=x*x*x^(2*t+1)+1 by omega] at h

/-- A divisor of the seed power persists throughout the valuation residue class. -/
theorem lift {b m q e : Nat} (seed : q ∣ b^m+1)
    (residue : e%(2*m)=m) : q∣b^e+1 := by
  let t := e/(2*m)
  have quotient := Nat.div_add_mod e (2*m)
  rw [residue] at quotient
  have shape : e = m*(2*t+1) := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm m 2]
    exact quotient.symm
  rw [shape,Nat.pow_mul]
  exact Nat.dvd_trans seed (odd_pow (b^m) t)

end OddPowerSeedLift
