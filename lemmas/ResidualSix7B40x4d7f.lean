import ResidualSix7From40To44x4d7f
import ResidualSix7From44To48x4d7f
import ResidualSix7From48To52x4d7f
import ResidualSix7From52To56x4d7f
import ResidualSix7From56To60x4d7f
import ResidualSix7From60To64x4d7f
import ResidualSix7From64To68x4d7f
import ResidualSix7From68To72x4d7f

/-! Exact integer calculation over a contiguous six-slot exponent interval. -/

namespace ResidualEffectiveBound

theorem sixNumerator7At40 : rangeSlice5911 (sixSlice4d7f 7 3) 40 32 = [] :=
  (joinSlices5911 (joinSlices5911 (joinSlices5911 (joinSlices5911 (joinSlices5911 (joinSlices5911 (joinSlices5911 six7From40To44 six7From44To48) six7From48To52) six7From52To56) six7From56To60) six7From60To64) six7From64To68) six7From68To72)

end ResidualEffectiveBound
