import SingerLagExact

/-! Arithmetic of the ten-lag test with half-width at most 1/500000. -/

namespace W91.SingerEffectiveArithmetic

open W91.SingerLagExact

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- The larger of the two endpoint sums is below a fixed rational cap. -/
theorem endpoint_cap :
    totalErrorAt (1/500000) (1/10000) (7/12) tenMagnitudes < 760697/50000 := by
  decide +kernel

/-- Exact score after using this cap and the rational bounds on π and √3. -/
theorem cap_score :
    (446:ℚ)-2*((433/250)/(176/21))*(427+378+312+238+165+102+53+20+4)+
      2*(176/21)*(760697/50000)= -(2001413/1650000) := by
  norm_num

/-- The optimized score with the unrounded endpoint is strictly below −1.2129. -/
theorem endpoint_score :
    (446:ℚ)-2*(427+378+312+238+165+102+53+20+4)*(433/250)/(176/21)+
      2*(176/21)*totalErrorAt (1/500000) (1/10000) (7/12) tenMagnitudes < -(12129/10000) :=
  ten_effective_upper_negative

end W91.SingerEffectiveArithmetic
