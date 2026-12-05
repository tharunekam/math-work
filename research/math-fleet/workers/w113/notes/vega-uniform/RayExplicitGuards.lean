prelude
import RayExplicitMinimum

namespace VegaRayPolicies.ExplicitMinimum
open VegaC00Primitive
noncomputable section

def namedMaximum (m : Nat) : Bool :=
  either (Nat.beq m 3139) (either (Nat.beq m 4268) (Nat.beq m 4739))

def maximalMass (m : Nat) : Bool := Nat.beq (mass capacity m) 32

/-- The three counters count maximizers, violations of the bound, and discrepancies
from the three explicitly named masks, respectively. -/
def massCounters (m : Nat) : Nat :=
  Nat.add (choose (maximalMass m) 1) (Nat.add
    (choose (Nat.ble 33 (mass capacity m)) 256)
    (choose (no (equalBool (maximalMass m) (namedMaximum m))) 65536))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem exact_independent_maxima : Eq (sumIndependent massCounters 13 0) 3 := rfl

theorem original_pentagon_mass : Eq (tabulateSum 5 capacity) 26 := rfl

theorem named_masks_are_independent : Eq (every 13 (fun i =>
  both (either (no (bit 3139 i)) (canAdd 3139 i))
    (both (either (no (bit 4268 i)) (canAdd 4268 i))
      (either (no (bit 4739 i)) (canAdd 4739 i))))) true := rfl

end
end VegaRayPolicies.ExplicitMinimum
#print axioms VegaRayPolicies.ExplicitMinimum.exact_independent_maxima
#print axioms VegaRayPolicies.ExplicitMinimum.original_pentagon_mass
#print axioms VegaRayPolicies.ExplicitMinimum.named_masks_are_independent
