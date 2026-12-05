import Three62
import BitSharp69

namespace Green17Sharp83
def red : Nat := 73789228236385845248
def blue : Nat := 9671332767688797011804159
def color := Nat.testBit red

theorem witness : Green17Three62.Free color 83 ∧ Green17Three62.Hit color 83 ∧
    Green17Prefix204.count color 0 83=5 := by
  have pure : Green17BitWitness.cleared red 2 (83/2)=true := by decide +kernel
  have noBlue : Green17BitWitness.cleared blue 16 (83/16)=true := by decide +kernel
  have covers : Green17BitWitness.cover red blue 83=true := by decide +kernel
  exact ⟨Green17BitWitness.free red 83 pure,
    Green17BitWitness.hit red blue 83 covers noBlue,by decide +kernel⟩

#print axioms witness
end Green17Sharp83
