import SunDigitArithmeticStatesA62e

namespace SunDigitArithmeticDataA62e

open SunPeelingCertificateA639

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk0_verified :
    checkArithmeticSegment arithPeriod1 arithRows1
      period rows arithSteps0 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk1_verified :
    checkArithmeticSegment arithPeriod2 arithRows2
      arithPeriod1 arithRows1 arithSteps1 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk2_verified :
    checkArithmeticSegment arithPeriod3 arithRows3
      arithPeriod2 arithRows2 arithSteps2 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk3_verified :
    checkArithmeticSegment arithPeriod4 arithRows4
      arithPeriod3 arithRows3 arithSteps3 = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem arithmetic_chunk4_verified :
    checkArithmeticSegment arithPeriod5 arithRows5
      arithPeriod4 arithRows4 arithSteps4 = true := by
  decide +kernel

end SunDigitArithmeticDataA62e
