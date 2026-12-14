import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked093 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path093 (codeAt 2976) path094 (codeAt 3008) = true := by decide +kernel

theorem transition093 :
    R path093 (codeAt 2976) = R path094 (codeAt 3008) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path093 (codeAt 2976) path094 (codeAt 3008) checked093

end E1052Session9a73.Row841
