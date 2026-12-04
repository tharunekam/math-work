import Join
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
namespace W40PackedValidate
theorem short1024 : range 1024 8192 = true := by
  iterate 5 (all_goals apply halves)
  all_goals as_aux_lemma => decide +kernel
end W40PackedValidate
#print axioms W40PackedValidate.short1024
