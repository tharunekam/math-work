prelude
import SquareSupportRows

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OeisA67599Research

theorem square_case_e02 :
    checkFactorChoices squareTailRows (2^2) (22)=true := by
  decide +kernel

end OeisA67599Research
