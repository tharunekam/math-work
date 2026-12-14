import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked048 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path048 (codeAt 1536) path049 (codeAt 1568) = true := by decide +kernel

theorem transition048 :
    R path048 (codeAt 1536) = R path049 (codeAt 1568) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path048 (codeAt 1536) path049 (codeAt 1568) checked048

end E1052Session9a73.Row841
