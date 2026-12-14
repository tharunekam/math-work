import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked045 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path045 (codeAt 1440) path046 (codeAt 1472) = true := by decide +kernel

theorem transition045 :
    R path045 (codeAt 1440) = R path046 (codeAt 1472) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path045 (codeAt 1440) path046 (codeAt 1472) checked045

end E1052Session9a73.Row841
