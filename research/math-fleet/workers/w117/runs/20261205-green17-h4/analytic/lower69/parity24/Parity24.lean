import ParityBound

/-! A single original 278-cell feasibility check with a sparse even class bounds both parity cardinalities. -/

namespace Green17ParityBound
open Green17Prefix204 Green17Tight139

def RefutesEvenBelow (k : Nat) : Prop :=
  ∀ f : Nat → Bool, Original278 f → count (fun i => f (2*i)) 0 139 < k → False

theorem total_from_refutation {k : Nat} (proof : RefutesEvenBelow k)
    (f : Nat → Bool) (m : Original278 f) : 2*k≤count f 0 278 := by
  apply (both_of_even k (fun g h => Nat.le_of_not_gt (proof g h)) f m).2

theorem twenty_four (proof : RefutesEvenBelow 12) (f : Nat → Bool) (m : Original278 f) :
    24≤count f 0 278 := total_from_refutation proof f m

#print axioms twenty_four
end Green17ParityBound
