prelude
import FullChecker
namespace OMA.W315FirstRed
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem closed_P110H2B4U001 : ClosedState 218 (0x200001005000400201040400000000000000, 0x2000000000000000000000000002082900000010100000000000000) :=
  reject6_sound (g := 2) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 3) (code := 0x3bda68f) (by decide) (by decide +kernel)
end OMA.W315FirstRed
