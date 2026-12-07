module
public import WordCountBlock
@[expose] public section
namespace W844.PackedWordLanes
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
noncomputable def block63 : PLift (test 64512 1024 = true) := ⟨by decide +kernel⟩
theorem valid63 : Valid 64512 1024 := valid_of_test _ _ block63.down
end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.valid63
