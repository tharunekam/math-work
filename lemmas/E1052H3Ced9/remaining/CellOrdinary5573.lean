import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5573
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[90]? = some 5573 ∧
    ordinaryCells[90]? = some 0xf1def7df6800fb47a3aef5d63a83f5d463afbeadbd7eaf5f57683ada3eb6b7b7bd777bbdefab41fff57a3bd7fd7beebadbaf56ebae8df6dad7d5f6d2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5573 0xf1def7df6800fb47a3aef5d63a83f5d463afbeadbd7eaf5f57683ada3eb6b7b7bd777bbdefab41fff57a3bd7fd7beebadbaf56ebae8df6dad7d5f6d2c = true := by decide +kernel

theorem closed : (searchMode 5573 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5573
