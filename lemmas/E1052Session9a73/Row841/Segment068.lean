import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked068 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path068 (codeAt 2176) path069 (codeAt 2208) = true := by decide +kernel

theorem transition068 :
    R path068 (codeAt 2176) = R path069 (codeAt 2208) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path068 (codeAt 2176) path069 (codeAt 2208) checked068

end E1052Session9a73.Row841
