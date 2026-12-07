module
prelude
public import PairDifferenceSaturation
public import DescendingRowAudit

@[expose] public section
namespace Erdos41.SingerGap61

set_option maxRecDepth 131072
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1000000

def row : List Nat := [0,3432,8082,8107,8805,15251,17763,18567,19001,27249,32139,35336,40064,41346,50103,53511,58045,60660,62685,63994,65528,72534,74676,78074,89188,89272,95210,96457,100579,105621,108875,110170,113180,113436,115645,125493,125717,133620,136345,138188,141421,141872,148407,150735,152695,155311,158874,160394,164589,164994,185043,188394,189062,189934,190310,194723,197521,201442,204604,213861,214064,215750,386075]

theorem ordinary : PrefixTransplant.B3 (fun a => a∈row) :=
  DescendingRowAudit.increasing_row row (by decide +kernel)

theorem band : PairDifferenceSaturation.mask row % 2^46066 = 2^46066-1 := by
  decide +kernel

theorem separated {P : Nat → Prop} (B : PrefixTransplant.B3 P)
    (sub : ∀ a∈row, P a) {u v : Nat} (hu : P u) (hv : P v)
    (fresh : u∉row ∨ v∉row) (order : u<v) : 46066 ≤ v-u :=
  PairDifferenceSaturation.fresh_gap B row sub band hu hv fresh order

end Erdos41.SingerGap61
#print axioms Erdos41.SingerGap61.ordinary
#print axioms Erdos41.SingerGap61.band
#print axioms Erdos41.SingerGap61.separated
