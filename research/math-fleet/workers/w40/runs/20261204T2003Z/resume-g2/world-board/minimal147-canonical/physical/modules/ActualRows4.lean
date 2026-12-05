import ActualCover

/-! Canonical Erdős 107 proof component ActualRows4. -/
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g4 : PLift (nodes4.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f4 : PLift (nodes4.all rowFast = true) := ⟨by decide +kernel⟩
end W40FullCover
#print axioms W40FullCover.g4
#print axioms W40FullCover.f4
