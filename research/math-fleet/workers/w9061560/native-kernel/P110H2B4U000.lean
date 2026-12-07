prelude
import FullChecker
namespace OMA.W315FirstRed
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem closed_P110H2B4U000 : ClosedState 218 (0x200001005000c00201040400000000000000, 0x2000000000000000000000000002082100000010100000000000000) :=
  reject6_sound (g := 0) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 0) (code := 0x0) (by decide) (by decide +kernel)
end OMA.W315FirstRed
