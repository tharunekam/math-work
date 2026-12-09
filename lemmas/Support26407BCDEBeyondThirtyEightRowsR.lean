prelude
import Support26407BCDEBeyondThirtyEightCriterion
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyEightRowsR
open Support26407BCDEBeyondThirtyEightCriterion Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Exact singleton window after suppliers 225618225631 and 451236451261. -/
theorem window451236451261 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 225618225631 ++ [451236451261])+1, upper (enlarged 225618225631 ++ [451236451261])) =
    (207492289355,207492294022) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked451236451261 : Checked (enlarged 225618225631 ++ [451236451261]) := by
  constructor <;> decide +kernel

/-- Exact singleton window after suppliers 225618225631 and 740756237461. -/
theorem window740756237461 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 225618225631 ++ [740756237461])+1, upper (enlarged 225618225631 ++ [740756237461])) =
    (175882392154,175882395507) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked740756237461 : Checked (enlarged 225618225631 ++ [740756237461]) := by
  constructor <;> decide +kernel

/-- Exact singleton window after suppliers 225618225631 and 1481512583167. -/
theorem window1481512583167 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 225618225631 ++ [1481512583167])+1, upper (enlarged 225618225631 ++ [1481512583167])) =
    (157217788742,157217791421) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked1481512583167 : Checked (enlarged 225618225631 ++ [1481512583167]) := by
  constructor <;> decide +kernel

#print axioms window451236451261
#print axioms checked451236451261
#print axioms window740756237461
#print axioms checked740756237461
#print axioms window1481512583167
#print axioms checked1481512583167
end Support26407BCDEBeyondThirtyEightRowsR
