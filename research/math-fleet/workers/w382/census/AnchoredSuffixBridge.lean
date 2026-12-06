import SparseSuffix

namespace Erdos142Interval90.AnchoredPrefix
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

theorem frontFree {selection : Nat → Bool} (free : Free selection 90) : Free selection 45 := by
  intro start step positive inside first second third fourth
  exact free start step positive (by omega) first second third fourth

theorem contains_of_mask {selection : Nat → Bool} {word anchor : Nat}
    (exactWord : mask selection 0 45 = word) (included : anchor &&& word = anchor) :
    Contains selection 45 anchor := by
  intro point inside bit
  have both := congrArg (fun n : Nat => n.testBit point) included
  change (anchor &&& word).testBit point = anchor.testBit point at both
  simp only [Nat.testBit_and, bit, Bool.true_and] at both
  have observed := mask_testBit selection 0 45 point inside
  rw [exactWord, Nat.zero_add] at observed
  exact observed.symm.trans both

theorem total_of_suffix {selection : Nat → Bool}
    (size : count selection 0 45 = 22) (suffix : count selection 45 45 ≤ 18) :
    count selection 0 90 ≤ 40 := by
  have split : count selection 0 90 = count selection 0 45 + count selection 45 45 :=
    count_append selection 0 45 45
  omega

end Erdos142Interval90.AnchoredPrefix
