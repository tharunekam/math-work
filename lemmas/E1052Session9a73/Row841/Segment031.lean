import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked031 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path031 (codeAt 992) path032 (codeAt 1024) = true := by decide +kernel

theorem transition031 :
    R path031 (codeAt 992) = R path032 (codeAt 1024) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path031 (codeAt 992) path032 (codeAt 1024) checked031

end E1052Session9a73.Row841
