module
public import WordCountBlock
@[expose] public section
namespace W844.PackedWordLanes
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def block0 : PLift (test 0 1024 = true) := ⟨by decide +kernel⟩
theorem valid0 : Valid 0 1024 := valid_of_test _ _ block0.down
end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.valid0
