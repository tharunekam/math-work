import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12641
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[357]? = some 12641 ∧
    ordinaryCells[357]? = some 0x1f6bac001e89fbe3dfefaeb75ff7fed77dd47df576b751d1d7a31b7aebd6bfed5badf7beaf6803aebaebadbfebfed75daea36ebddbfed7db775aebbb7bd7bddbfedf6fabdf77bead1f6bfedbab5b2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12641 0x1f6bac001e89fbe3dfefaeb75ff7fed77dd47df576b751d1d7a31b7aebd6bfed5badf7beaf6803aebaebadbfebfed75daea36ebddbfed7db775aebbb7bd7bddbfedf6fabdf77bead1f6bfedbab5b2b = true := by decide +kernel

theorem closed : (searchMode 12641 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12641
