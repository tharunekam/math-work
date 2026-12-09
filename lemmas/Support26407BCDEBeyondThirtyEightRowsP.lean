prelude
import Support26407BCDEBeyondThirtyEightCriterion
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyEightRowsP
open Support26407BCDEBeyondThirtyEightCriterion Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- Exact singleton window after suppliers 92594535421 and 1804423130623. -/
theorem window1804423130623 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 92594535421 ++ [1804423130623])+1, upper (enlarged 92594535421 ++ [1804423130623])) =
    (8780546290171,8780554649159) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked1804423130623 : Checked (enlarged 92594535421 ++ [1804423130623]) := by
  constructor <;> decide +kernel

/-- Exact singleton window after suppliers 92594535421 and 4541118036991. -/
theorem window4541118036991 :
    (Support26407BCDEBeyondThirtyEightCriterion.cutoff (enlarged 92594535421 ++ [4541118036991])+1, upper (enlarged 92594535421 ++ [4541118036991])) =
    (2232781886147,2232782426655) := by decide +kernel

/-- No successor formed from the unused anchors and the powers of 2 and 41
can lie in this singleton window. -/
theorem checked4541118036991 : Checked (enlarged 92594535421 ++ [4541118036991]) := by
  constructor <;> decide +kernel

#print axioms window1804423130623
#print axioms checked1804423130623
#print axioms window4541118036991
#print axioms checked4541118036991
end Support26407BCDEBeyondThirtyEightRowsP
