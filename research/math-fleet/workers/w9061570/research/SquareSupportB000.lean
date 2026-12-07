prelude
import SquareSupportRows

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OeisA67599Research

theorem square_branch_000 :
    checkFactorChoices (squareTailRows.drop 4) 4 22=true := by
  decide +kernel

end OeisA67599Research
