prelude
import Support26407BCDEBeyondThirtyEightCriterion
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyEightRowsQ
open Support26407BCDEBeyondThirtyEightCriterion Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Exact singleton window after suppliers 137437872127 and 289075604863. -/
theorem window289075604863 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 137437872127 ++ [289075604863])+1, upper (enlarged 137437872127 ++ [289075604863])) =
    (1365117320361,1365117522406) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked289075604863 : Checked (enlarged 137437872127 ++ [289075604863]) := by
  constructor <;> decide +kernel

/-- Exact singleton window after suppliers 137437872127 and 370378118731. -/
theorem window370378118731 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 137437872127 ++ [370378118731])+1, upper (enlarged 137437872127 ++ [370378118731])) =
    (670287611511,670287660221) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked370378118731 : Checked (enlarged 137437872127 ++ [370378118731]) := by
  constructor <;> decide +kernel

#print axioms window289075604863
#print axioms checked289075604863
#print axioms window370378118731
#print axioms checked370378118731
end Support26407BCDEBeyondThirtyEightRowsQ
