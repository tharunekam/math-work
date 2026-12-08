import ConicObserverFamilyTable
import Mathlib.Tactic.IntervalCases

namespace Erdos132.ConicForest

def spokeDigit (word pin : Nat) : Nat := (word/6^pin)%6

/-- A genuine seven-spoke word is recovered at each originally numbered
pin, including the most significant position and any leading zero labels. -/
theorem original_digit (labels : Nat → Nat) (bounded : ∀ i,i<7 → labels i<6)
    (i : Nat) (hi : i<7) : spokeDigit (wordKey labels) i=labels i := by
  have key : wordKey labels=labels 0+6*labels 1+36*labels 2+216*labels 3+
      1296*labels 4+7776*labels 5+46656*labels 6 := by
    change (((((((0+labels 0*6^0)+labels 1*6^1)+labels 2*6^2)+labels 3*6^3)+
      labels 4*6^4)+labels 5*6^5)+labels 6*6^6=_
    omega
  have a:=bounded 0 (by decide)
  have b:=bounded 1 (by decide)
  have c:=bounded 2 (by decide)
  have d:=bounded 3 (by decide)
  have e:=bounded 4 (by decide)
  have f:=bounded 5 (by decide)
  have g:=bounded 6 (by decide)
  unfold spokeDigit
  rw [key]
  interval_cases i <;> norm_num <;> omega

end Erdos132.ConicForest
#print axioms Erdos132.ConicForest.original_digit
