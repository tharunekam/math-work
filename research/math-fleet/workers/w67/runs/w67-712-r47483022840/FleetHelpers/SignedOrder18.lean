prelude
import Init.Omega

namespace FleetHelpers.SignedOrder18

def bound : Nat → Nat
  | 0 => 455
  | k+1 => ((19+k)*bound k)/(16+k)

/-- Every hereditary sequence of upper counts satisfying the triple-deletion inequality obeys
this stronger recurrence once the equality case at order 18 has been eliminated. -/
theorem upper (u : Nat → Nat) (base : u 18 ≤ 455)
    (transfer : ∀ n : Nat, 18 ≤ n → (n-2)*u (n+1) ≤ (n+1)*u n)
    (k : Nat) : u (18+k) ≤ bound k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    have t := transfer (18+k) (by omega)
    have pos : 0 < 16+k := by omega
    have key : 18+k-2=16+k := by omega
    have key' : 18+k+1=19+k := by omega
    rw [key,key'] at t
    have m := Nat.mul_le_mul_left (19+k) ih
    change u (18+(k+1)) ≤ ((19+k)*bound k)/(16+k)
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm, show 18+(k+1)=19+k by omega]
    exact Nat.le_trans t m

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem order26 : bound 8 = 1443 := by decide +kernel
theorem order64 : bound 46 = 23037 := by decide +kernel
theorem order177 : bound 159 = 502121 := by decide +kernel
theorem order256 : bound 238 = 1527130 := by decide +kernel

theorem ratios :
    200*1443 = 111*2600 ∧
    38*502121 < 21*908600 ∧
    276352*1527130 = 152713*2763520 := by decide +kernel

#print axioms upper
#print axioms order256
#print axioms ratios
end FleetHelpers.SignedOrder18
