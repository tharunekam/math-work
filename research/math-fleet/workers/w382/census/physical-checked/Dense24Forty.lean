import PhysicalDense24

namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema

theorem cardinal_of_mask {s : Nat → Bool} {w : Nat} (fixed : mask s 0 45 = w) :
    count s 0 45 = count w.testBit 0 45 := by
  have field (i : Nat) (inside : i < 45) : w.testBit i = s i := by
    have actual := mask_testBit s 0 45 i inside
    simpa only [fixed,Nat.zero_add] using actual
  apply Nat.le_antisymm
  · apply count_mono
    intro i lo hi on
    rw [field i (by omega),on]
  · apply count_mono
    intro i lo hi on
    rw [←field i (by omega),on]

theorem dense24_forty {words : List Nat} (covered : CatalogueCovered words)
    (checked : words.all recognises = true) {s : Nat → Bool} (free : Free s 90)
    (high : 24 ≤ count s 0 45) : count s 0 90 ≤ 40 := by
  have right := dense24_right covered checked free high
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  rcases from_catalogue covered checked free high with h | h
  · have card := cardinal_of_mask h
    have exactSize : count first24.testBit 0 45 = 24 := by decide +kernel
    omega
  · have card := cardinal_of_mask h
    have exactSize : count second24.testBit 0 45 = 24 := by decide +kernel
    omega

#print axioms dense24_forty
end Erdos142Interval90.PhysicalDecision.Checked
