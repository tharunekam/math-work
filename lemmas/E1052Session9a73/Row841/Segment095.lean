import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked095 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path095 (codeAt 3040) path096 (codeAt 3072) = true := by decide +kernel

theorem transition095 :
    R path095 (codeAt 3040) = R path096 (codeAt 3072) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path095 (codeAt 3040) path096 (codeAt 3072) checked095

end E1052Session9a73.Row841
