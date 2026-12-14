import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked102 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path102 (codeAt 3264) path103 (codeAt 3296) = true := by decide +kernel

theorem transition102 :
    R path102 (codeAt 3264) = R path103 (codeAt 3296) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path102 (codeAt 3264) path103 (codeAt 3296) checked102

end E1052Session9a73.Row841
