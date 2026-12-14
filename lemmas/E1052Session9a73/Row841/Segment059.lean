import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked059 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path059 (codeAt 1888) path060 (codeAt 1920) = true := by decide +kernel

theorem transition059 :
    R path059 (codeAt 1888) = R path060 (codeAt 1920) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path059 (codeAt 1888) path060 (codeAt 1920) checked059

end E1052Session9a73.Row841
