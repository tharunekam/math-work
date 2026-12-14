import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked087 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path087 (codeAt 2784) path088 (codeAt 2816) = true := by decide +kernel

theorem transition087 :
    R path087 (codeAt 2784) = R path088 (codeAt 2816) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path087 (codeAt 2784) path088 (codeAt 2816) checked087

end E1052Session9a73.Row841
