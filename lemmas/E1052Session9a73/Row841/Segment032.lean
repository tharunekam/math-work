import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked032 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path032 (codeAt 1024) path033 (codeAt 1056) = true := by decide +kernel

theorem transition032 :
    R path032 (codeAt 1024) = R path033 (codeAt 1056) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path032 (codeAt 1024) path033 (codeAt 1056) checked032

end E1052Session9a73.Row841
