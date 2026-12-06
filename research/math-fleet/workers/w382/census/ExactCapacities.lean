import ForwardCap45

namespace FourTermInterval.ExactCapacities

def maxima : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 24]

def witnesses : List Nat := [0, 1, 3, 7, 7, 23, 55, 55, 183, 439, 951, 951, 951, 5863, 5863, 27099, 27099, 112823, 112823, 374967, 374967, 1423543, 1423543, 6003255, 6003255, 29735095, 29735095, 96843959, 231061687, 231061687, 767932599, 767932599, 767932599, 7350354871, 15940289463, 15940289463, 15940289463, 84659766199, 84659766199, 84659766199, 677277092315, 677277092315, 677277092315, 6226927551415, 6226927551415, 31804531573431]

/-- An ordinary finite check of every possible start and positive difference. -/
def passes (width word : Nat) : Bool :=
  decide (∀ a d : Fin width, 0 < d.val → a.val + 3*d.val < width →
    ¬ (word.testBit a.val = true ∧ word.testBit (a.val+d.val) = true ∧
       word.testBit (a.val+2*d.val) = true ∧ word.testBit (a.val+3*d.val) = true))

theorem free_of_passes {width word : Nat} (checked : passes width word = true) :
    Free word.testBit width := by
  intro start step positive inside p0 p1 p2 p3
  have valid : ∀ a d : Fin width, 0 < d.val → a.val + 3*d.val < width →
      ¬ (word.testBit a.val = true ∧ word.testBit (a.val+d.val) = true ∧
         word.testBit (a.val+2*d.val) = true ∧ word.testBit (a.val+3*d.val) = true) :=
    of_decide_eq_true checked
  exact valid ⟨start, by omega⟩ ⟨step, by omega⟩ positive inside ⟨p0,p1,p2,p3⟩

private def checkedAt (width : Nat) : Bool :=
  let word := witnesses[width]!
  passes width word && decide (count word.testBit 0 width = maxima[width]!)

set_option maxHeartbeats 0 in
private theorem all_witnesses : (List.range 46).all checkedAt = true := by decide +kernel

/-- The table records both a universal upper bound and a concrete attaining selection. -/
theorem sharp (width : Nat) (within : width ≤ 45) :
    (∀ selection : Nat → Bool, Free selection width → count selection 0 width ≤ maxima[width]!) ∧
      Free (witnesses[width]!).testBit width ∧
      count (witnesses[width]!).testBit 0 width = maxima[width]! := by
  have fits : width < 46 := by omega
  have checked := List.all_eq_true.mp all_witnesses width (List.mem_range.mpr fits)
  change (passes width witnesses[width]! &&
    decide (count (witnesses[width]!).testBit 0 width = maxima[width]!)) = true at checked
  obtain ⟨free, size⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨Capped.ForwardCap45.all width fits, free_of_passes free, of_decide_eq_true size⟩

theorem upper_iff (width limit : Nat) (within : width ≤ 45) :
    (∀ selection : Nat → Bool, Free selection width → count selection 0 width ≤ limit) ↔
      maxima[width]! ≤ limit := by
  obtain ⟨upper, free, size⟩ := sharp width within
  constructor
  · intro universal
    have bound := universal _ free
    rw [size] at bound
    exact bound
  · intro bound selection restricted
    exact Nat.le_trans (upper selection restricted) bound

end FourTermInterval.ExactCapacities
