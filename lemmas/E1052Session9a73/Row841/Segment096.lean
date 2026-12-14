import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked096 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path096 (codeAt 3072) path097 (codeAt 3104) = true := by decide +kernel

theorem transition096 :
    R path096 (codeAt 3072) = R path097 (codeAt 3104) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path096 (codeAt 3072) path097 (codeAt 3104) checked096

end E1052Session9a73.Row841
