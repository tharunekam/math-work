module
public import CachedScalarGate

@[expose] public section
namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def cached2 : PLift (Gate 32768 1015808 11 (-80159280)) := ⟨fromCached (by decide +kernel)⟩
end W844MiddleSlice4_1.ScalarRows
#print axioms W844MiddleSlice4_1.ScalarRows.cached2
