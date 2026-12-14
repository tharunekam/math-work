import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked094 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path094 (codeAt 3008) path095 (codeAt 3040) = true := by decide +kernel

theorem transition094 :
    R path094 (codeAt 3008) = R path095 (codeAt 3040) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path094 (codeAt 3008) path095 (codeAt 3040) checked094

end E1052Session9a73.Row841
