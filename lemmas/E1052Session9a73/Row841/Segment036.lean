import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked036 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path036 (codeAt 1152) path037 (codeAt 1184) = true := by decide +kernel

theorem transition036 :
    R path036 (codeAt 1152) = R path037 (codeAt 1184) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path036 (codeAt 1152) path037 (codeAt 1184) checked036

end E1052Session9a73.Row841
