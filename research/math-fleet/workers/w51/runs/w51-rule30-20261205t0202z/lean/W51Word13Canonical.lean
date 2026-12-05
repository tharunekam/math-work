import FormalConjectures.Other.Rule30
import W51Word13Rotation

/-! The canonical period-eleven center exclusion for all onsets and rotations. -/

namespace W51.Word13

/-- No translate of the period-eleven word with black phases 0, 2 and 3
is an eventual tail of the canonical singleton center column. -/
theorem canonical (N rotation : Nat) :
    ¬ (∀ t : Nat, Rule30.centerColumn (N+t)=phaseBit ((t+rotation)%11)) :=
  excludes_rotation Rule30.state (fun _ => rfl) (fun _ _ => rfl) N rotation

#print axioms canonical
end W51.Word13
