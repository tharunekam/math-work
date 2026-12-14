import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked105 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path105 (codeAt 3360) path106 (codeAt 3392) = true := by decide +kernel

theorem transition105 :
    R path105 (codeAt 3360) = R path106 (codeAt 3392) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path105 (codeAt 3360) path106 (codeAt 3392) checked105

end E1052Session9a73.Row841
