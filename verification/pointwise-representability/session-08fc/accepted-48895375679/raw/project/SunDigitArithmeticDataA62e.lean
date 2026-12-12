import SunDigitArithmeticBlock00A62e
import SunDigitArithmeticBlock05A62e
import SunDigitArithmeticBlock10A62e
import SunDigitArithmeticBlock15A62e
import SunDigitArithmeticBlock20A62e
import SunDigitArithmeticBlock25A62e

namespace SunDigitArithmeticDataA62e

open SunPeelingCertificateA639

/-- The unchanged terminal arithmetic guard is checked once. -/
private theorem arithmetic_terminal_verified :
    checkArithmetic 2027025 coreRows [] = true := by
  decide +kernel

-- Compose the imported proofs without normalizing the recursive tests again.
attribute [local irreducible] checkArithmetic checkArithmeticSegment in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
/-- Kernel-checked blocks reconstruct the exact original complete checker. -/
theorem arithmetic_verified :
    checkArithmetic period rows steps = true := by
  have h28 := checkArithmeticSegment_then arithSteps28 ([])
    arithPeriod28 2027025 arithRows28 coreRows arithmetic_chunk28_verified arithmetic_terminal_verified
  have h27 := checkArithmeticSegment_then arithSteps27 (arithSteps28 ++ [])
    arithPeriod27 arithPeriod28 arithRows27 arithRows28 arithmetic_chunk27_verified h28
  have h26 := checkArithmeticSegment_then arithSteps26 (arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod26 arithPeriod27 arithRows26 arithRows27 arithmetic_chunk26_verified h27
  have h25 := checkArithmeticSegment_then arithSteps25 (arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod25 arithPeriod26 arithRows25 arithRows26 arithmetic_chunk25_verified h26
  have h24 := checkArithmeticSegment_then arithSteps24 (arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod24 arithPeriod25 arithRows24 arithRows25 arithmetic_chunk24_verified h25
  have h23 := checkArithmeticSegment_then arithSteps23 (arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod23 arithPeriod24 arithRows23 arithRows24 arithmetic_chunk23_verified h24
  have h22 := checkArithmeticSegment_then arithSteps22 (arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod22 arithPeriod23 arithRows22 arithRows23 arithmetic_chunk22_verified h23
  have h21 := checkArithmeticSegment_then arithSteps21 (arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod21 arithPeriod22 arithRows21 arithRows22 arithmetic_chunk21_verified h22
  have h20 := checkArithmeticSegment_then arithSteps20 (arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod20 arithPeriod21 arithRows20 arithRows21 arithmetic_chunk20_verified h21
  have h19 := checkArithmeticSegment_then arithSteps19 (arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod19 arithPeriod20 arithRows19 arithRows20 arithmetic_chunk19_verified h20
  have h18 := checkArithmeticSegment_then arithSteps18 (arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod18 arithPeriod19 arithRows18 arithRows19 arithmetic_chunk18_verified h19
  have h17 := checkArithmeticSegment_then arithSteps17 (arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod17 arithPeriod18 arithRows17 arithRows18 arithmetic_chunk17_verified h18
  have h16 := checkArithmeticSegment_then arithSteps16 (arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod16 arithPeriod17 arithRows16 arithRows17 arithmetic_chunk16_verified h17
  have h15 := checkArithmeticSegment_then arithSteps15 (arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod15 arithPeriod16 arithRows15 arithRows16 arithmetic_chunk15_verified h16
  have h14 := checkArithmeticSegment_then arithSteps14 (arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod14 arithPeriod15 arithRows14 arithRows15 arithmetic_chunk14_verified h15
  have h13 := checkArithmeticSegment_then arithSteps13 (arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod13 arithPeriod14 arithRows13 arithRows14 arithmetic_chunk13_verified h14
  have h12 := checkArithmeticSegment_then arithSteps12 (arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod12 arithPeriod13 arithRows12 arithRows13 arithmetic_chunk12_verified h13
  have h11 := checkArithmeticSegment_then arithSteps11 (arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod11 arithPeriod12 arithRows11 arithRows12 arithmetic_chunk11_verified h12
  have h10 := checkArithmeticSegment_then arithSteps10 (arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod10 arithPeriod11 arithRows10 arithRows11 arithmetic_chunk10_verified h11
  have h9 := checkArithmeticSegment_then arithSteps9 (arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod9 arithPeriod10 arithRows9 arithRows10 arithmetic_chunk9_verified h10
  have h8 := checkArithmeticSegment_then arithSteps8 (arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod8 arithPeriod9 arithRows8 arithRows9 arithmetic_chunk8_verified h9
  have h7 := checkArithmeticSegment_then arithSteps7 (arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod7 arithPeriod8 arithRows7 arithRows8 arithmetic_chunk7_verified h8
  have h6 := checkArithmeticSegment_then arithSteps6 (arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod6 arithPeriod7 arithRows6 arithRows7 arithmetic_chunk6_verified h7
  have h5 := checkArithmeticSegment_then arithSteps5 (arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod5 arithPeriod6 arithRows5 arithRows6 arithmetic_chunk5_verified h6
  have h4 := checkArithmeticSegment_then arithSteps4 (arithSteps5 ++ arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod4 arithPeriod5 arithRows4 arithRows5 arithmetic_chunk4_verified h5
  have h3 := checkArithmeticSegment_then arithSteps3 (arithSteps4 ++ arithSteps5 ++ arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod3 arithPeriod4 arithRows3 arithRows4 arithmetic_chunk3_verified h4
  have h2 := checkArithmeticSegment_then arithSteps2 (arithSteps3 ++ arithSteps4 ++ arithSteps5 ++ arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod2 arithPeriod3 arithRows2 arithRows3 arithmetic_chunk2_verified h3
  have h1 := checkArithmeticSegment_then arithSteps1 (arithSteps2 ++ arithSteps3 ++ arithSteps4 ++ arithSteps5 ++ arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    arithPeriod1 arithPeriod2 arithRows1 arithRows2 arithmetic_chunk1_verified h2
  have h0 := checkArithmeticSegment_then arithSteps0 (arithSteps1 ++ arithSteps2 ++ arithSteps3 ++ arithSteps4 ++ arithSteps5 ++ arithSteps6 ++ arithSteps7 ++ arithSteps8 ++ arithSteps9 ++ arithSteps10 ++ arithSteps11 ++ arithSteps12 ++ arithSteps13 ++ arithSteps14 ++ arithSteps15 ++ arithSteps16 ++ arithSteps17 ++ arithSteps18 ++ arithSteps19 ++ arithSteps20 ++ arithSteps21 ++ arithSteps22 ++ arithSteps23 ++ arithSteps24 ++ arithSteps25 ++ arithSteps26 ++ arithSteps27 ++ arithSteps28 ++ [])
    period arithPeriod1 rows arithRows1 arithmetic_chunk0_verified h1
  exact h0

attribute [local irreducible] checkArithmetic Eligible in
/-- All 231 exact original deletion steps are arithmetically eligible, and
their final remaining rows are the exact original core at period 2027025. -/
theorem original_schedule_eligible : Eligible period rows steps :=
  checkArithmetic_sound period rows steps arithmetic_verified

end SunDigitArithmeticDataA62e
