prelude
import FullChecker

namespace OMA.GreenP110Replay.OriginalPackets
open OMA.W315FirstRed
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem terminal_cap1_first_split : ClosedState 218 (0x1000005014008100800200400000000000, 0x2000000000000000000000000002082000055555500000000000000) :=
  reject6_sound (N := 218) (g := 0)
    (r0 := 4) (r1 := 2) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0) (r6 := 0)
    (height := 0) (code := 0x0)
    (s := (0x1000005014008100800200400000000000, 0x2000000000000000000000000002082000055555500000000000000)) (by decide) (by decide +kernel)

#print axioms terminal_cap1_first_split
end OMA.GreenP110Replay.OriginalPackets
