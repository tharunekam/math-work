import SmallAnchor29Part00
import SmallAnchor29Part01
import SmallAnchor29Part02
import SmallAnchor29Part03
import SmallAnchor29Part04
import SmallAnchor29Part05
import SmallAnchor29Part06

/-! A disjoint-progression packing certificate for r₄(29) ≤ 17. -/

namespace FourTermInterval.SmallBank.Certified29

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem combined : Branch 29 17 [] [] :=
  (split 12 (by decide) (split 18 (by decide) (split 15 (by decide) (split 9 (by decide) branch0 (split 21 (by decide) branch1 (split 16 (by decide) branch2 (split 6 (by decide) branch3 branch4)))) (split 16 (by decide) (split 14 (by decide) branch5 (split 20 (by decide) branch6 (split 6 (by decide) branch7 branch8))) (split 6 (by decide) branch9 (split 13 (by decide) branch10 branch11)))) (split 10 (by decide) (split 8 (by decide) (split 14 (by decide) branch12 (split 6 (by decide) branch13 (split 11 (by decide) branch14 (split 16 (by decide) branch15 branch16)))) (split 11 (by decide) branch17 (split 16 (by decide) branch18 branch19))) (split 17 (by decide) (split 7 (by decide) branch20 (split 13 (by decide) (split 15 (by decide) branch21 branch22) branch23)) (split 8 (by decide) (split 16 (by decide) branch24 (split 4 (by decide) branch25 branch26)) (split 9 (by decide) branch27 branch28))))) (split 19 (by decide) (split 13 (by decide) (split 16 (by decide) (split 22 (by decide) branch29 (split 10 (by decide) branch30 (split 17 (by decide) branch31 branch32))) (split 7 (by decide) branch33 (split 17 (by decide) branch34 (split 23 (by decide) (split 18 (by decide) branch35 branch36) branch37)))) (split 21 (by decide) (split 23 (by decide) branch38 (split 20 (by decide) branch39 branch40)) (split 11 (by decide) (split 15 (by decide) branch41 (split 14 (by decide) branch42 branch43)) (split 22 (by decide) branch44 (split 9 (by decide) branch45 branch46))))) (split 10 (by decide) (split 7 (by decide) (split 4 (by decide) branch47 (split 9 (by decide) branch48 (split 16 (by decide) branch49 branch50))) (split 18 (by decide) (split 14 (by decide) branch51 branch52) (split 15 (by decide) branch53 (split 6 (by decide) branch54 branch55)))) (split 9 (by decide) (split 13 (by decide) (split 17 (by decide) branch56 (split 11 (by decide) branch57 branch58)) (split 3 (by decide) branch59 (split 11 (by decide) branch60 branch61))) (split 20 (by decide) (split 14 (by decide) branch62 (split 22 (by decide) branch63 branch64)) (split 11 (by decide) branch65 branch66))))))

theorem upper29 {s : Nat → Bool} (h : Free s 29) : count s 0 29 ≤ 17 :=
  combined s h (by simp) (by simp)

#print axioms upper29

end FourTermInterval.SmallBank.Certified29
