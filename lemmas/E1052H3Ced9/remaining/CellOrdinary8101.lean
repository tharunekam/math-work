import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8101
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[184]? = some 8101 ∧
    ordinaryCells[184]? = some 0x78003ac757af5f68dbb75d5d7683afabd7d5d77bbebef51faffbfeba8ddb777bd6bb77d47b76d75d6ebb75d5f5aebed76bfeaed0000077a03bd1debac0007d01f47d7007bd07aea1ebaf5e0275875badd757d7bfffeaed6ef5b47fdbaeaed75edddbeac7d5bdbdebbbddef7d5a37db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8101 0x78003ac757af5f68dbb75d5d7683afabd7d5d77bbebef51faffbfeba8ddb777bd6bb77d47b76d75d6ebb75d5f5aebed76bfeaed0000077a03bd1debac0007d01f47d7007bd07aea1ebaf5e0275875badd757d7bfffeaed6ef5b47fdbaeaed75edddbeac7d5bdbdebbbddef7d5a37db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 8101 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8101
