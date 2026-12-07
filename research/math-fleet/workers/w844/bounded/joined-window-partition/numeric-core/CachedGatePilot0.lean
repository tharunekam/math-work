module
public import CachedScalarGate

@[expose] public section
namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def cached0 : PLift (Gate 32768 983040 0 (-392850665)) := ⟨fromCached (by decide +kernel)⟩
end W844MiddleSlice4_1.ScalarRows
#print axioms W844MiddleSlice4_1.ScalarRows.cached0
