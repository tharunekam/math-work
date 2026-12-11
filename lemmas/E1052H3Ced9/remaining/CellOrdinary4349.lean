import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary4349
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[53]? = some 4349 ∧
    ordinaryCells[53]? = some 0x370000007a83df51f6badd401faead76d01ac7df575ebae8375d6fa8ebadd407aeadbead7d5d7b6800003a0368eb80c69bdbfffd5f5f76ba80ebadff5d7aebefb7debed6beaeedf77aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 4349 0x370000007a83df51f6badd401faead76d01ac7df575ebae8375d6fa8ebadd407aeadbead7d5d7b6800003a0368eb80c69bdbfffd5f5f76ba80ebadff5d7aebefb7debed6beaeedf77aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 4349 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary4349
