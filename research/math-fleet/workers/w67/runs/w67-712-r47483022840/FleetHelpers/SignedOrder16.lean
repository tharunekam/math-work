prelude
import Init.Omega

namespace FleetHelpers.SignedOrder16

def bound : Nat → Nat
  | 0 => 312
  | k+1 => ((17+k)*bound k)/(14+k)

/-- Every hereditary sequence of upper counts satisfying the triple-deletion inequality obeys
this stronger recurrence from the sixteen-point ceiling of 312. -/
theorem upper (u : Nat → Nat) (base : u 16 ≤ 312)
    (transfer : ∀ n : Nat, 16 ≤ n → (n-2)*u (n+1) ≤ (n+1)*u n)
    (k : Nat) : u (16+k) ≤ bound k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    have t := transfer (16+k) (by omega)
    have pos : 0 < 14+k := by omega
    have key : 16+k-2=14+k := by omega
    have key' : 16+k+1=17+k := by omega
    rw [key,key'] at t
    have m := Nat.mul_le_mul_left (17+k) ih
    change u (16+(k+1)) ≤ ((17+k)*bound k)/(14+k)
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm, show 16+(k+1)=17+k by omega]
    exact Nat.le_trans t m

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

/-- A local deletion bound also transfers when ordinary and hole counts are recorded separately. -/
theorem signed_step (k e h : Nat)
    (localCap : (14+k)*e ≤ (17+k)*bound k+(14+k)*h) :
    e ≤ bound (k+1)+h := by
  change e ≤ ((17+k)*bound k)/(14+k)+h
  by_cases ok : e ≤ ((17+k)*bound k)/(14+k)+h
  · exact ok
  · have large : ((17+k)*bound k)/(14+k)+h+1 ≤ e := by omega
    have mul := Nat.mul_le_mul_left (14+k) large
    have eq := Nat.mod_add_div ((17+k)*bound k) (14+k)
    have lt := Nat.mod_lt ((17+k)*bound k) (show 0<14+k by omega)
    simp only [Nat.mul_add,Nat.mul_one] at mul
    omega

theorem order17 : bound 1 = 378 := by decide +kernel

theorem order18 : bound 2 = 453 := by decide +kernel

theorem order19 : bound 3 = 537 := by decide +kernel

theorem order26 : bound 10 = 1435 := by decide +kernel

theorem order177 : bound 161 = 499205 := by decide +kernel

theorem order256 : bound 240 = 1518273 := by decide +kernel

theorem order1024 : bound 1008 = 98027060 := by decide +kernel

theorem order4096 : bound 4080 = 6287530904 := by decide +kernel

theorem ratio4096 : 1430607360*6287530904 = 785941363*(4096*4095*4094/6) := by decide +kernel

theorem bracket256 :
    5493*1381760 < 10000*759073 ∧ 100*1518273 < 55*2763520 := by decide +kernel

/-- M=100k leaves an inverse-support gap of 1/(1400k).
Multiplication by 700 removes the scalar denominators. -/
theorem support_margin (k : Nat) (positive : 1≤k) :
    9200*k+1120 ≤ 10353*k := by omega

#print axioms upper
#print axioms signed_step
#print axioms order4096
#print axioms ratio4096
#print axioms bracket256
#print axioms support_margin
end FleetHelpers.SignedOrder16
