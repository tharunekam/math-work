module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Omega
public import Init.Tactics
public import Init.ByCases
public import Init.RCases
@[expose] public section
namespace CofactorResidueLift

/-- Every odd multiple of d gives the same residue after insertion of any positive scale. -/
theorem odd_multiple {L d z : Nat} (hL : 0<L) (hd : 0<d) (odd : z%2=1) (div : d∣z) :
    (L*z)%(2*(L*d)) = L*d := by
  obtain ⟨u,rfl⟩ := div
  have ou : u%2=1 := by
    have small := Nat.mod_lt u (by decide : 0<2)
    by_cases h : u%2=0
    · rw [Nat.mul_mod,h,Nat.mul_zero] at odd
      contradiction
    · omega
  have hu := Nat.div_add_mod u 2
  rw [ou] at hu
  let m := L*d
  have pos : 0<m := Nat.mul_pos hL hd
  have fm : m*u = m+(2*m)*(u/2) := by
    calc m*u = m*(2*(u/2)+1) := congrArg (fun y => m*y) hu.symm
         _ = m+(2*m)*(u/2) := by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm m 2,Nat.add_comm]
  change (L*(d*u))%(2*(L*d)) = L*d
  rw [←Nat.mul_assoc]
  change (m*u)%(2*m)=m
  rw [fm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem odd_affine {a s j : Nat} (ha : a%2=1) (hs : 2∣s) : (a+s*j)%2=1 := by
  obtain ⟨k,rfl⟩ := hs
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,ha]
end CofactorResidueLift
