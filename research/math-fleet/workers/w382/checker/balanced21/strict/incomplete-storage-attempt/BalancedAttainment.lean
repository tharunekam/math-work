import PackedFree

namespace Erdos142Interval90.BalancedAttainment
open FourTermInterval

def parentBoard : Nat := 1146619972325717625661873243
def sharpBoard : Nat := 1146619972325708279813037147

private theorem hit {s : Nat → Bool} {i j a d : Nat} (free : Free s 90)
    (keep : ∀ x, x ≠ i → x ≠ j → parentBoard.testBit x = true → s x = true)
    (positive : 0 < d) (inside : a+3*d < 90)
    (p : parentBoard.testBit a = true) (q : parentBoard.testBit (a+d) = true)
    (r : parentBoard.testBit (a+2*d) = true) (t : parentBoard.testBit (a+3*d) = true) :
    i = a ∨ i = a+d ∨ i = a+2*d ∨ i = a+3*d ∨
    j = a ∨ j = a+d ∨ j = a+2*d ∨ j = a+3*d := by
  apply Classical.byContradiction
  intro missed
  exact free a d positive inside (keep _ (by omega) (by omega) p)
    (keep _ (by omega) (by omega) q) (keep _ (by omega) (by omega) r)
    (keep _ (by omega) (by omega) t)

set_option maxHeartbeats 0 in
/-- Four physical progressions force the two missing sites for every free subset
retaining the rest of this 42-point board. Positions here are zero based. -/
theorem only_removal {s : Nat → Bool} {i j : Nat} (order : i < j) (free : Free s 90)
    (keep : ∀ x, x ≠ i → x ≠ j → parentBoard.testBit x = true → s x = true) :
    i = 39 ∧ j = 43 := by
  have first := hit (a:=39) (d:=3) free keep (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have second := hit (a:=40) (d:=3) free keep (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have third := hit (a:=14) (d:=25) free keep (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have fourth := hit (a:=38) (d:=5) free keep (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  omega

theorem sharp : Free sharpBoard.testBit 90 ∧ count sharpBoard.testBit 0 45 = 19 ∧
    count sharpBoard.testBit 45 45 = 21 ∧ count sharpBoard.testBit 0 90 = 40 := by
  exact ⟨PackedFree.sound _ _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem removed : parentBoard ^^^ (2^39 ||| 2^43) = sharpBoard := by decide +kernel

#print axioms only_removal
#print axioms sharp
#print axioms removed
end Erdos142Interval90.BalancedAttainment
