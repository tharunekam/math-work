import ActualCover

/-! Canonical Erdős 107 proof component ActualRows12. -/
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g12 : PLift (nodes12.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f12 : PLift (nodes12.all rowFast = true) := ⟨by decide +kernel⟩
end W40FullCover
#print axioms W40FullCover.g12
#print axioms W40FullCover.f12
