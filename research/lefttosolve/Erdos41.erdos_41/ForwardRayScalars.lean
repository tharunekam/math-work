module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.ForwardRayScalars

def scale (b s i : Nat) := b^i*s

theorem succ (b s i : Nat) : scale b s (i+1) = b*scale b s i := by
  simp only [scale,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]

theorem mono (b s i j : Nat) (bp : 0<b) (h : i≤j) : scale b s i≤scale b s j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right bp h)

theorem first (b s i : Nat) (bp : 0<b) : s≤scale b s i := by
  simpa only [scale,Nat.pow_zero,Nat.one_mul] using mono b s 0 i bp (Nat.zero_le i)

theorem derivative (b M t a d R : Nat) (hi : a≤(b*t)^3) (low : (b*M)*t*d<R) :
    M^3*a*d^3<R^3 := by
  have enlarged := Nat.mul_le_mul_right (d^3) (Nat.mul_le_mul_left (M^3) hi)
  have small := Nat.pow_lt_pow_left low (by decide : 3 ≠ 0)
  have e : M^3*(b*t)^3*d^3=((b*M)*t*d)^3 := by
    simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [e] at enlarged
  exact Nat.lt_of_le_of_lt enlarged small

end Erdos41.ForwardRayScalars
#print axioms Erdos41.ForwardRayScalars.first
#print axioms Erdos41.ForwardRayScalars.derivative
