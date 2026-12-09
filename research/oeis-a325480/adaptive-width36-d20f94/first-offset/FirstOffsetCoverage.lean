import FirstOffsetFormula

namespace Owner36FirstOffset

/-- Every conclusion is vacuous at the two repeated owners and above the last
admissible first offset. The interval endpoints follow the registered convention. -/
theorem outsideFirst {i : Nat} (lo : 25 ≤ i) (hi : i < 35) (P : Nat → Prop) :
    (∀ j, i ≤ j → j < i+1 → validFirst 36 i j = true → P j) ∧
    (∀ j, 35 ≤ j → j < 36 → validFirst 36 i j = true → P j) ∧
    (∀ j, i+36 ≤ j → j < 71 → validFirst 36 i j = true → P j) := by
  have reject (j : Nat) (bound : j < 71) (hv : validFirst 36 i j = true) :
      j ≠ i ∧ j ≠ 35 ∧ j < i+36 :=
    (validFirst_iff (N := 36) (i := i) (j := j) hi bound).mp hv
  constructor
  · intro j a b hv
    have h := reject j (by omega) hv
    omega
  constructor
  · intro j a b hv
    have h := reject j (by omega) hv
    omega
  · intro j a b hv
    have h := reject j b hv
    omega

def counts36 : List Nat :=
  (List.range 10).map fun k => ((List.range 71).filter fun j => validFirst 36 (25+k) j).length

theorem stageOneCounts : counts36 = [59,60,61,62,63,64,65,66,67,68] := by decide +kernel
theorem admissibleFirstOffsets : counts36.sum = 635 := by rw [stageOneCounts]; decide
theorem excludedFirstOffsets : 710 - counts36.sum = 75 := by rw [admissibleFirstOffsets]

#print axioms outsideFirst
#print axioms stageOneCounts
#print axioms admissibleFirstOffsets
#print axioms excludedFirstOffsets
end Owner36FirstOffset
