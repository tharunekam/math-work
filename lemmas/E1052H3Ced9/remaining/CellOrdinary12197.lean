import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12197
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[337]? = some 12197 ∧
    ordinaryCells[337]? = some 0x3706def7abbd583eedefd469b7b7bdbdef51baefeadebfb4007af5bafa83feffabaddf5aeadefa83ef56fab7ad7fffdffff55daed7fd5db406faef6eaf6ea0ffb56eb68fababbb7bd777bbdefaba80ebedb5f56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12197 0x3706def7abbd583eedefd469b7b7bdbdef51baefeadebfb4007af5bafa83feffabaddf5aeadefa83ef56fab7ad7fffdffff55daed7fd5db406faef6eaf6ea0ffb56eb68fababbb7bd777bbdefaba80ebedb5f56ed2e = true := by decide +kernel

theorem closed : (searchMode 12197 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12197
