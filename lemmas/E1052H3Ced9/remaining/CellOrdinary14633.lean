import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14633
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[439]? = some 14633 ∧
    ordinaryCells[439]? = some 0x7f7b5b01f5a098f7d5f513d7fdff577beaffb6b1d75d68000ed7475d68ffff7fffd7fffdffff55b6f6ed01d6d1b10eadafab7776dff6b6dd5bd63dd6ef7bd7f7f77f6dff6ef77ddefab41bdaedfedbab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14633 0x7f7b5b01f5a098f7d5f513d7fdff577beaffb6b1d75d68000ed7475d68ffff7fffd7fffdffff55b6f6ed01d6d1b10eadafab7776dff6b6dd5bd63dd6ef7bd7f7f77f6dff6ef77ddefab41bdaedfedbab5b2f = true := by decide +kernel

theorem closed : (searchMode 14633 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14633
