import Four69Rules

/-! The fixed parity models preserve every original three- and seventeen-term progression. -/
namespace Green17Embed139
open Green17Tight139 Green17Four69

def mask0 : Nat := 0x4000210000810080044200080010000
def mask1 : Nat := 0x4000800211000804080004200010000

structure Model (p mask : Nat) (f : Nat → Bool) : Prop where
  geometric : Original278 f
  fixed : ∀ j : Nat, j<139 → f (2*j+p)=mask.testBit j

theorem fixedTrue {f : Nat → Bool} {p mask : Nat} (m : Model p mask f) (i : Nat)
    (fit : i<139) (bit : mask.testBit i=true) (bad : f (2*i+p)=false) : False := by
  have h := m.fixed i fit
  rw [bit,bad] at h
  contradiction

theorem fixedFalse {f : Nat → Bool} {p mask : Nat} (m : Model p mask f) (i : Nat)
    (fit : i<139) (bit : mask.testBit i=false) (bad : f (2*i+p)=true) : False := by
  have h := m.fixed i fit
  rw [bit,bad] at h
  contradiction

#print axioms fixedTrue
#print axioms fixedFalse
end Green17Embed139
