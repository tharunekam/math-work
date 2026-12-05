import Three62
import BitSharp69

/-! The two reflected sparse 61-cell colorings show that the 62-cell lower bound is sharp. -/
namespace Green17Sharp61
namespace Left
def red : Nat := 17592320327680
def blue : Nat := 2305825416893366271
def color := Nat.testBit red

theorem witness : Green17Three62.Free color 61 ∧ Green17Three62.Hit color 61 ∧
    Green17Prefix204.count color 0 61=3 := by
  have pure : Green17BitWitness.cleared red 2 (61/2)=true := by decide +kernel
  have noBlue : Green17BitWitness.cleared blue 16 (61/16)=true := by decide +kernel
  have covers : Green17BitWitness.cover red blue 61=true := by decide +kernel
  exact ⟨Green17BitWitness.free red 61 pure,
    Green17BitWitness.hit red blue 61 covers noBlue,by decide +kernel⟩

#print axioms witness
end Left
namespace Right
def red : Nat := 17600776044544
def blue : Nat := 2305825408437649407
def color := Nat.testBit red

theorem witness : Green17Three62.Free color 61 ∧ Green17Three62.Hit color 61 ∧
    Green17Prefix204.count color 0 61=3 := by
  have pure : Green17BitWitness.cleared red 2 (61/2)=true := by decide +kernel
  have noBlue : Green17BitWitness.cleared blue 16 (61/16)=true := by decide +kernel
  have covers : Green17BitWitness.cover red blue 61=true := by decide +kernel
  exact ⟨Green17BitWitness.free red 61 pure,
    Green17BitWitness.hit red blue 61 covers noBlue,by decide +kernel⟩

#print axioms witness
end Right
end Green17Sharp61
