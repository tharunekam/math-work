prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.TwelveRowIndegree

theorem minimumIndegree (outgoing incoming blanks : Int)
    (partition : outgoing + incoming + blanks = 11)
    (rowBound : outgoing ≤ 5)
    (smallCommonDegree : incoming ≤ 3 → blanks ≤ 2) :
    4 ≤ incoming := by
  omega

theorem weightedZeroThree (q p : Int) (hq : 0 ≤ q) (hq' : q ≤ 3)
    (equation : 3*q + 4*p = 12) : q = 0 ∧ p = 3 := by
  omega

theorem weightedOneThree (q p : Int) (hq : 0 ≤ q) (hq' : q ≤ 3)
    (equation : 3*q + 4*p = 11) : q = 1 ∧ p = 2 := by
  omega

theorem weightedIsolateThree (q p : Int) (hq : 0 ≤ q) (hq' : q ≤ 3)
    (equation : 3*q + 4*p = 14) : q = 2 ∧ p = 2 := by
  omega

theorem weightedTwoRow (q p : Int) (hq : 0 ≤ q) (hq' : q ≤ 3)
    (equation : 3*q + 4*p = 21) : q = 3 ∧ p = 3 := by
  omega

theorem fourSupported (supportedP used elsewhere : Int)
    (supportedLower : 4 ≤ supportedP) (usedLower : supportedP ≤ used)
    (elsewhereNonnegative : 0 ≤ elsewhere) (total : used + elsewhere = 4) :
    supportedP = 4 ∧ used = 4 ∧ elsewhere = 0 := by
  omega

theorem noFourRowArcBudget (remaining : Int) (nonnegative : 0 ≤ remaining)
    (budget : 4*1 + 3*2 + 2*3 + remaining = 3*4) : False := by
  omega

end FleetHelpers.TwelveRowIndegree
