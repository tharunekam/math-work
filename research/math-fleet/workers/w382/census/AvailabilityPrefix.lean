import AvailabilityCatalogue
import PrefixCatalogue

namespace FourTermInterval.AvailabilityCatalogue
open FourTermInterval.Capped FourTermInterval.Extrema FourTermInterval.PrefixCatalogue

/-- Start an availability-aware classifier after an exact initial mask. The accepted
predicate may describe a certificate lookup, a residual list, or their union. -/
theorem accept_prefix {width depth remaining population needed initialWord : Nat}
    {score : Nat → Nat → Nat → Nat} {accept : Nat → Bool}
    (bounded : ValidScore width score) (table : Nat → List (ForwardCapped.Rule width))
    (partition : depth+remaining = width) (range : initialWord < 2^depth)
    (balance : count initialWord.testBit 0 depth + needed = population)
    (checked : classify score accept table remaining depth initialWord
      (PrefixCatalogue.bans table initialWord depth) initialWord needed = true)
    {selection : Nat → Bool} (free : Free selection width)
    (initial : mask selection 0 depth = initialWord) (total : count selection 0 width = population) :
    accept (mask selection 0 width) = true := by
  have before (point : Nat) (inside : point < depth) : initialWord.testBit point = selection point := by
    simpa only [initial, Nat.zero_add] using mask_testBit selection 0 depth point inside
  have past (point : Nat) (member : initialWord.testBit point = true) : selection point = true := by
    by_cases inside : point < depth
    · exact (before point inside).symm.trans member
    · have outside : initialWord.testBit point = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le range
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : depth ≤ point)))
      rw [outside] at member
      contradiction
  have initialCount : count selection 0 depth = count (fun point => initialWord.testBit point) 0 depth := by
    apply FourTermInterval.GroupedMask.count_agree
    intro point _ inside
    exact (before point (by omega)).symm
  have fullCount := count_append selection 0 depth remaining
  rw [partition, Nat.zero_add] at fullCount
  rw [total, initialCount] at fullCount
  have tailCount : needed = count selection depth remaining := Nat.add_left_cancel (balance.trans fullCount)
  have accepted := AvailabilityCatalogue.complete table free (bounded selection free)
    remaining depth initialWord (PrefixCatalogue.bans table initialWord depth) initialWord needed (Nat.le_of_eq partition)
    past (bans_sound table free past depth) tailCount checked
  have combined := mask_append selection 0 depth remaining
  rw [partition, initial, Nat.zero_add] at combined
  rw [combined]
  exact accepted

end FourTermInterval.AvailabilityCatalogue
