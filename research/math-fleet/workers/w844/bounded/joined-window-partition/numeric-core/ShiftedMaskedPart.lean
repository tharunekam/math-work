module
public import CachedLevels

@[expose] public section
namespace W844MiddleSlice4_1.CachedLevels

theorem moveShift (u mask r : Nat) :
    (u &&& (mask <<< r)) >>> r = (u >>> r) &&& mask := by
  rw [Nat.shiftRight_and_distrib]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mul_div_cancel mask (Nat.two_pow_pos r)]

def shiftSum (value strideMask : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => shiftSum value strideMask r + ((value >>> r) &&& strideMask)

theorem shiftSum_eq (value strideMask r : Nat) :
    shiftSum value strideMask r = sumClasses value strideMask r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change shiftSum value strideMask r + _ =
      sumClasses value strideMask r + ((value &&& (strideMask <<< r)) >>> r)
    rw [ih, moveShift]

end W844MiddleSlice4_1.CachedLevels
#print axioms W844MiddleSlice4_1.CachedLevels.moveShift
#print axioms W844MiddleSlice4_1.CachedLevels.shiftSum_eq
