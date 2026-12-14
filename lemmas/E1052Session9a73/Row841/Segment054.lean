import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked054 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path054 (codeAt 1728) path055 (codeAt 1760) = true := by decide +kernel

theorem transition054 :
    R path054 (codeAt 1728) = R path055 (codeAt 1760) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path054 (codeAt 1728) path055 (codeAt 1760) checked054

end E1052Session9a73.Row841
