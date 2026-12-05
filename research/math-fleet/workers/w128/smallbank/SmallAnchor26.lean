import SmallAnchor26Part00
import SmallAnchor26Part01
import SmallAnchor26Part02
import SmallAnchor26Part03
import SmallAnchor26Part04
import SmallAnchor26Part05

/-! A disjoint-progression packing certificate for r₄(26) ≤ 15. -/

namespace FourTermInterval.SmallBank.Certified26

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem combined : Branch 26 15 [] [] :=
  (split 10 (by decide) (split 12 (by decide) (split 8 (by decide) (split 14 (by decide) branch0 (split 6 (by decide) branch1 (split 9 (by decide) branch2 (split 16 (by decide) branch3 branch4)))) (split 11 (by decide) (split 13 (by decide) branch5 (split 9 (by decide) branch6 (split 16 (by decide) branch7 branch8))) (split 16 (by decide) (split 14 (by decide) branch9 branch10) (split 15 (by decide) branch11 (split 6 (by decide) branch12 branch13))))) (split 7 (by decide) (split 13 (by decide) branch14 (split 8 (by decide) (split 9 (by decide) branch15 (split 6 (by decide) branch16 branch17)) (split 4 (by decide) branch18 branch19))) (split 15 (by decide) (split 20 (by decide) branch20 (split 17 (by decide) branch21 branch22)) (split 14 (by decide) (split 18 (by decide) branch23 (split 2 (by decide) branch24 branch25)) (split 16 (by decide) branch26 branch27))))) (split 17 (by decide) (split 15 (by decide) (split 13 (by decide) (split 11 (by decide) branch28 (split 19 (by decide) branch29 (split 9 (by decide) branch30 (split 14 (by decide) branch31 branch32)))) (split 16 (by decide) branch33 (split 21 (by decide) branch34 branch35))) (split 9 (by decide) (split 13 (by decide) (split 5 (by decide) branch36 branch37) (split 14 (by decide) branch38 (split 7 (by decide) branch39 branch40))) (split 20 (by decide) (split 14 (by decide) branch41 branch42) (split 11 (by decide) branch43 branch44)))) (split 9 (by decide) (split 6 (by decide) (split 12 (by decide) branch45 (split 7 (by decide) branch46 branch47)) (split 13 (by decide) (split 11 (by decide) branch48 (split 1 (by decide) branch49 branch50)) (split 19 (by decide) branch51 branch52))) (split 16 (by decide) (split 12 (by decide) (split 8 (by decide) branch53 branch54) (split 22 (by decide) branch55 branch56)) (split 8 (by decide) (split 2 (by decide) branch57 branch58) (split 21 (by decide) branch59 branch60))))))

theorem upper26 {s : Nat → Bool} (h : Free s 26) : count s 0 26 ≤ 15 :=
  combined s h (by simp) (by simp)

#print axioms upper26

end FourTermInterval.SmallBank.Certified26
