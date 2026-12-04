import SevenHighStrongData
import SharpPackedChild0
import SharpPackedChild1
import SharpPackedRoot

/-! Recheck the identical source-derived packed fixture with staged Strong arithmetic. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHighStrongPackingPilot

theorem child0_checked : SevenHighStrong.sharpCheck [] 64 [63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 63464
    SevenHigh.PackingPilot.Child0.certificate = true := by decide +kernel
#print axioms child0_checked

theorem child1_checked : SevenHighStrong.sharpCheck [] 64 [131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 131072
    SevenHigh.PackingPilot.Child1.certificate = true := by decide +kernel
#print axioms child1_checked

theorem root_checked : SevenHighStrong.sharpCheck [([63463, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 63464), ([131071, 10333, 7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547], 131072)] 64 [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547] 7934
    SevenHigh.PackingPilot.Root.certificate = true := by decide +kernel
#print axioms root_checked

end SevenHighStrongPackingPilot
