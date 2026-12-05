import ActualCover

/-! Canonical Erdős 107 proof component ActualRows1. -/
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g1 : PLift (nodes1.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f1 : PLift (nodes1.all rowFast = true) := ⟨by decide +kernel⟩
end W40FullCover
#print axioms W40FullCover.g1
#print axioms W40FullCover.f1
