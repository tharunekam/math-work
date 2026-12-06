import W51BlackPairDelay

/-! A four-edge cycle witnesses a lower average waiting time of 17/2
for the abstraction retaining twenty eastern bits. The finite transition
words encode individual exterior choices. -/

namespace W51.SharpPairCycle
open W51.SevenHistory W51.BlackPairDelay

theorem necessary_ratio (value : Nat → Int) (a b : Int)
    (law : ∀ word : Nat, word<2^31 →
      a*(delay word : Int)+value ((east 511 word (delay word) >>> 2)%2^20)≤
        b+value (word%2^20)) : 17*a≤2*b := by
  have edge0 := law 34532947 (by decide)
  have edge1 := law 16265644 (by decide)
  have edge2 := law 672563 (by decide)
  have edge3 := law 16518188 (by decide)
  change a*9+value 537004≤b+value 978515 at edge0
  change a*8+value 672563≤b+value 537004 at edge1
  change a*9+value 789548≤b+value 672563 at edge2
  change a*8+value 978515≤b+value 789548 at edge3
  omega

#print axioms necessary_ratio
end W51.SharpPairCycle
