import Init

namespace Erdos132.FivePowerSupport

private def outer (center : Bool) (i : Nat) : Bool :=
  (i == 1) || (i == 4) || (center && (i == 0))

theorem outer_shift :
    ∀ (center : Bool) (shift : Fin 5),
      (∀ i : Fin 5, outer center i.val = outer center ((i.val + 5 - shift.val) % 5)) →
      shift = 0 := by decide

theorem consecutive_shift :
    ∀ shift : Fin 5,
      (∀ i : Fin 5, ((i.val == 0) || (i.val == 1)) =
        ((((i.val + 5 - shift.val) % 5) == 0) || (((i.val + 5 - shift.val) % 5) == 4))) →
      shift = 1 := by decide

end Erdos132.FivePowerSupport

#print axioms Erdos132.FivePowerSupport.outer_shift
#print axioms Erdos132.FivePowerSupport.consecutive_shift
