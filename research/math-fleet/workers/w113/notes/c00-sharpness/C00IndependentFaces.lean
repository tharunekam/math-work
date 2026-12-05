prelude
import C00PrimitiveGuard

namespace VegaC00Primitive
noncomputable section

def onBoundary (m : Nat) : Bool := Nat.beq (mass capacity0 m) 2
def onUniform (m : Nat) : Bool := Nat.beq (mass uniform m) 5
def interior (m : Nat) : Bool := both (onBoundary m) (onUniform m)
def displayed (m : Nat) : Bool :=
  either (Nat.beq m 3139) (either (Nat.beq m 4268) (Nat.beq m 4739))
def isIndependent (m : Nat) : Bool :=
  every 13 (fun j => either (no (bit m j)) (canAdd m j))
def isMaximizer (m : Nat) : Bool := both (isIndependent m) (interior m)

/-- The three named interior masks each are independent and attain both capacity counts. -/
theorem three_displayed : Eq (both (isMaximizer 3139)
    (both (isMaximizer 4268) (isMaximizer 4739))) true := rfl

/-- The 8-bit lanes count the boundary, uniform and interior maximizers, then all
classification mismatches. All counts are at most the already proved 177 independent sets. -/
def codes (m : Nat) : Nat := Nat.add (choose (onBoundary m) 1)
  (Nat.add (choose (onUniform m) 256) (Nat.add (choose (interior m) 65536)
    (choose (no (equalBool (interior m) (displayed m))) 16777216)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem exact_counts_and_masks : Eq (sumIndependent codes 13 0)
    (Nat.add 45 (Nat.add (Nat.mul 4 256) (Nat.mul 3 65536))) := rfl

end
end VegaC00Primitive
#print axioms VegaC00Primitive.three_displayed
#print axioms VegaC00Primitive.exact_counts_and_masks
