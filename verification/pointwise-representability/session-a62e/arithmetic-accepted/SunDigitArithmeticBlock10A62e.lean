import SunDigitArithmeticStatesA62e

namespace SunDigitArithmeticDataA62e

open SunPeelingCertificateA639

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk10_verified :
    checkArithmeticSegment arithPeriod11 arithRows11
      arithPeriod10 arithRows10 arithSteps10 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk11_verified :
    checkArithmeticSegment arithPeriod12 arithRows12
      arithPeriod11 arithRows11 arithSteps11 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk12_verified :
    checkArithmeticSegment arithPeriod13 arithRows13
      arithPeriod12 arithRows12 arithSteps12 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk13_verified :
    checkArithmeticSegment arithPeriod14 arithRows14
      arithPeriod13 arithRows13 arithSteps13 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk14_verified :
    checkArithmeticSegment arithPeriod15 arithRows15
      arithPeriod14 arithRows14 arithSteps14 = true := by
  decide +kernel

end SunDigitArithmeticDataA62e
