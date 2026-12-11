import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21317
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[701]? = some 21317 ∧
    ordinaryCells[701]? = some 0xfedae003abb5da37dfdf77dfea0db71b777bfdbfeffdabab435d803ab5d6dd5ffff7fffd56d8fad76800df56df575d75dbdd6fd6bb7babdf7d5d6eed1dada301f6b751d5a3affad6def7ab5dbb1f6b636ebbdf7beeadd6f7bfafeddeedef7d5a3b6bedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21317 0xfedae003abb5da37dfdf77dfea0db71b777bfdbfeffdabab435d803ab5d6dd5ffff7fffd56d8fad76800df56df575d75dbdd6fd6bb7babdf7d5d6eed1dada301f6b751d5a3affad6def7ab5dbb1f6b636ebbdf7beeadd6f7bfafeddeedef7d5a3b6bedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 21317 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21317
