import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20857
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[683]? = some 20857 ∧
    ordinaryCells[683]? = some 0xf7b5f6b007d41f7d5d6dfaffb56dff51d76d00075d747a3ada3751c1db5a04f7bf6bfeabddbfed768eaeb5ddfad1d7b5d8f7dd7fd5d7bd7bdddbfedf63df77bead07a8ded75fedbab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20857 0xf7b5f6b007d41f7d5d6dfaffb56dff51d76d00075d747a3ada3751c1db5a04f7bf6bfeabddbfed768eaeb5ddfad1d7b5d8f7dd7fd5d7bd7bdddbfedf63df77bead07a8ded75fedbab5b2d = true := by decide +kernel

theorem closed : (searchMode 20857 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20857
