import GroundInput

namespace W402.LongestPath.Ground03
open W402.LongestPath

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def instruction (i : Nat) : Nat :=
  let word : Nat := 0x1090a1
  Ground.digit 7 word (i % 32)

private def bank (i : Nat) : Nat :=
  let word : Nat := 0x440820
  Ground.digit 12 word (i % 32)

private def save (i : Nat) : Nat :=
  let word : Nat := 0x0
  Ground.digit 1 word (i % 32)

private def multiple (_ : Nat) : List Nat := []

def input : Ground.Input := ⟨instruction, bank, multiple, fun i => save i == 1⟩

theorem checked : (Ground.run 3 input).isSome = true := by
  decide +kernel

end W402.LongestPath.Ground03

#print axioms W402.LongestPath.Ground03.checked
