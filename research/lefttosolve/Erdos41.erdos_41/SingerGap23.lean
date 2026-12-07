module
prelude
public import PairDifferenceSaturation
public import DescendingRowAudit

@[expose] public section
namespace Erdos41.SingerGap23

set_option maxRecDepth 131072
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1000000

def row : List Nat := [0,1617,2304,2827,3998,4053,4602,5379,5392,5457,5726,6481,6866,7199,7242,7295,8891,9073,9218,9381,9547,11235,11487,11963,15547]

theorem ordinary : PrefixTransplant.B3 (fun a => a∈row) :=
  DescendingRowAudit.increasing_row row (by decide +kernel)

theorem band : PairDifferenceSaturation.mask row % 2^4200 = 2^4200-1 := by
  decide +kernel

theorem separated {P : Nat → Prop} (B : PrefixTransplant.B3 P)
    (sub : ∀ a∈row, P a) {u v : Nat} (hu : P u) (hv : P v)
    (fresh : u∉row ∨ v∉row) (order : u<v) : 4200 ≤ v-u :=
  PairDifferenceSaturation.fresh_gap B row sub band hu hv fresh order

end Erdos41.SingerGap23
#print axioms Erdos41.SingerGap23.ordinary
#print axioms Erdos41.SingerGap23.band
#print axioms Erdos41.SingerGap23.separated
