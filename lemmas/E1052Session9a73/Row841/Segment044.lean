import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked044 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path044 (codeAt 1408) path045 (codeAt 1440) = true := by decide +kernel

theorem transition044 :
    R path044 (codeAt 1408) = R path045 (codeAt 1440) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path044 (codeAt 1408) path045 (codeAt 1440) checked044

end E1052Session9a73.Row841
