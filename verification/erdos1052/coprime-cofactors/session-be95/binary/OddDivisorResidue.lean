module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Int.Pow
public import Init.Tactics
public import Init.Omega
public import Init.RCases
public import Init.ByCases

@[expose] public section
namespace OddDivisorResidue

/-- An odd number divisible by d is congruent to d modulo 2d, even after
multiplying the number and both congruence parameters by the same positive L. -/
theorem scaled {L m d : Nat} (pos : 0<L) (odd : m%2=1) (dvd : d∣m) :
    (L*m) % (2*(L*d)) = L*d := by
  obtain ⟨u,hm⟩ := dvd
  have ud : u%2=1 := by
    by_cases hz : u%2=0
    · rw [hm,Nat.mul_mod,hz,Nat.mul_zero] at odd
      contradiction
    · omega
  have du : 0<d := by
    cases d with
    | zero => rw [Nat.zero_mul] at hm; omega
    | succ n => omega
  have ulift : u=1+2*(u/2) := by
    have e := Nat.div_add_mod u 2
    omega
  have form : L*m=L*d+(2*(L*d))*(u/2) := by
    calc
      L*m=(L*d)*u := by rw [hm,Nat.mul_assoc]
      _=(L*d)*(1+2*(u/2)) := congrArg (fun z : Nat => (L*d)*z) ulift
      _=_ := by rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (L*d) 2]
  have size : 0<L*d := Nat.mul_pos pos du
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
end OddDivisorResidue
