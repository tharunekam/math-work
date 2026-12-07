import BalancedSieve
import TruthSelections

namespace Erdos142Interval90.BalancedCrossing
open FourTermInterval FourTermInterval.Extrema

/-- Encode the forced omissions and the occupied facing sites in the same order. -/
def omittedBorder (w : Nat) := mask (forbids w) 0 22
def occupiedBorder (w : Nat) := mask (fun j => w.testBit (44-j)) 0 22

private theorem contact {l r j : Nat} (small : j < 22) :
    (omittedBorder l &&& occupiedBorder r).testBit j =
      (forbids l j && r.testBit (44-j)) := by
  simp only [omittedBorder,occupiedBorder,Nat.testBit_and,mask_testBit _ _ _ _ small,Nat.zero_add]

/-- The two 22-bit integers have disjoint support exactly when the directional
three-against-one condition holds at every physical site. -/
theorem border_iff (l r : Nat) :
    compatible l r = true ↔ omittedBorder l &&& occupiedBorder r = 0 := by
  constructor
  · intro ok
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases small : j < 22
    · rw [contact small]
      have off : (!(forbids l j && r.testBit (44-j))) = true :=
        List.all_eq_true.mp ok j (List.mem_range.mpr small)
      simpa only [Bool.not_eq_true'] using off
    · have bounded := TruthColumns.mask_bounded (forbids l) 0 22
      have off : (omittedBorder l).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      rw [Nat.testBit_and,off,Bool.false_and]
  · intro empty
    apply List.all_eq_true.mpr
    intro j element
    change (!(forbids l j && r.testBit (44-j))) = true
    rw [Bool.not_eq_true']
    rw [← contact (List.mem_range.mp element),empty,Nat.zero_testBit]

theorem border_pair {s : Nat → Bool} {l r : Nat} (free : Free s 90)
    (left : mask s 0 45 = l) (right : mask (Orientation.reflect 90 s) 0 45 = r) :
    omittedBorder l &&& occupiedBorder r = 0 ∧ omittedBorder r &&& occupiedBorder l = 0 := by
  obtain ⟨forward,backward⟩ := both free left right
  exact ⟨(border_iff l r).mp forward,(border_iff r l).mp backward⟩

#print axioms border_iff
#print axioms border_pair
end Erdos142Interval90.BalancedCrossing
