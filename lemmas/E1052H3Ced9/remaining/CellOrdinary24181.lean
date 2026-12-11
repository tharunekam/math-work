import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24181
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[824]? = some 24181 ∧
    ordinaryCells[824]? = some 0x1eb77401f7fad00075df6dea3b5daed76bbd401debeef6bbdbababe89d126d757bf7eff7faffffaad8000eddeb7fd56deaef7d5ad6fa83bfdff57db5d5b3636eaffffbfffeab6ffabb401defbedeefbedf51bd75b76edafb57ad1d6d1babbb77d6d006d1b5dad7d7a3eadb6eddf5b7bfb6f6f7debbbdef6fbdef7dfead018dfb6fab5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24181 0x1eb77401f7fad00075df6dea3b5daed76bbd401debeef6bbdbababe89d126d757bf7eff7faffffaad8000eddeb7fd56deaef7d5ad6fa83bfdff57db5d5b3636eaffffbfffeab6ffabb401defbedeefbedf51bd75b76edafb57ad1d6d1babbb77d6d006d1b5dad7d7a3eadb6eddf5b7bfb6f6f7debbbdef6fbdef7dfead018dfb6fab5b33 = true := by decide +kernel

theorem closed : (searchMode 24181 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24181
