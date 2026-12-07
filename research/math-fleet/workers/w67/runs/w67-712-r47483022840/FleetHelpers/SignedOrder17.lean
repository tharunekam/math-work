prelude
import Init.Omega

namespace FleetHelpers.SignedOrder17

def bound : Nat → Nat
  | 0 => 379
  | k+1 => ((18+k)*bound k)/(15+k)

/-- Every hereditary sequence of upper counts satisfying the triple-deletion inequality obeys
this stronger recurrence once the equality case at order seventeen has been eliminated. -/
theorem upper (u : Nat → Nat) (base : u 17 ≤ 379)
    (transfer : ∀ n : Nat, 17 ≤ n → (n-2)*u (n+1) ≤ (n+1)*u n)
    (k : Nat) : u (17+k) ≤ bound k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    have t := transfer (17+k) (by omega)
    have pos : 0 < 15+k := by omega
    have key : 17+k-2=15+k := by omega
    have key' : 17+k+1=18+k := by omega
    rw [key,key'] at t
    have m := Nat.mul_le_mul_left (18+k) ih
    change u (17+(k+1)) ≤ ((18+k)*bound k)/(15+k)
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm, show 17+(k+1)=18+k by omega]
    exact Nat.le_trans t m

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

theorem order18 : bound 1 = 454 := by decide +kernel

theorem order19 : bound 2 = 539 := by decide +kernel

theorem order26 : bound 9 = 1442 := by decide +kernel

theorem order177 : bound 160 = 501986 := by decide +kernel

theorem order256 : bound 239 = 1526732 := by decide +kernel

theorem order1024 : bound 1007 = 98573119 := by decide +kernel

theorem order4096 : bound 4079 = 6322555524 := by decide +kernel

theorem ratio4096 : 953738240*6322555524 = 526879627*(4096*4095*4094/6) := by decide +kernel

#print axioms upper
#print axioms order4096
#print axioms ratio4096
end FleetHelpers.SignedOrder17
