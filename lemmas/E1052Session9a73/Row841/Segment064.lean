import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked064 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path064 (codeAt 2048) path065 (codeAt 2080) = true := by decide +kernel

theorem transition064 :
    R path064 (codeAt 2048) = R path065 (codeAt 2080) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path064 (codeAt 2048) path065 (codeAt 2080) checked064

end E1052Session9a73.Row841
