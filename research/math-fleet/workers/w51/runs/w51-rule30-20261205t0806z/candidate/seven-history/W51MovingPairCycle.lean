import W51MovingPair

/-! The eighteen-cell reset abstraction has a six-edge cycle with total
waiting time fifty-two. Every integer-valued potential for all of its
transitions therefore has average cost at least twenty-six over three. -/

namespace W51.MovingPairCycle
open W51.BlackPairDelay W51.MovingPair

/-- A necessary coefficient inequality for every potential on the
eighteen retained cells. Each exterior completion is included explicitly
in the six concrete transition words. -/
theorem necessary_ratio (value : Nat → Int) (a b : Int)
    (law : ∀ word : Nat, word<2^29 →
      a*(delay word : Int)+value (reset word%2^18)≤b+value (word%2^18)) :
    26*a≤3*b := by
  have first := law 4731308 (by decide)
  have second := law 2573107 (by decide)
  have third := law 33680428 (by decide)
  have fourth := law 9509363 (by decide)
  have fifth := law 2374579 (by decide)
  have sixth := law 2367059 (by decide)
  change a*8+value 213811≤b+value 12716 at first
  change a*9+value 125996≤b+value 213811 at second
  change a*8+value 72179≤b+value 125996 at third
  change a*9+value 15283≤b+value 72179 at fourth
  change a*9+value 7763≤b+value 15283 at fifth
  change a*9+value 12716≤b+value 7763 at sixth
  omega

#print axioms necessary_ratio
end W51.MovingPairCycle
