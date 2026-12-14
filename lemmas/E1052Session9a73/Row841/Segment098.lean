import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked098 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path098 (codeAt 3136) path099 (codeAt 3168) = true := by decide +kernel

theorem transition098 :
    R path098 (codeAt 3136) = R path099 (codeAt 3168) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path098 (codeAt 3136) path099 (codeAt 3168) checked098

end E1052Session9a73.Row841
