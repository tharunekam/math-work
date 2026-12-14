import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked088 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path088 (codeAt 2816) path089 (codeAt 2848) = true := by decide +kernel

theorem transition088 :
    R path088 (codeAt 2816) = R path089 (codeAt 2848) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path088 (codeAt 2816) path089 (codeAt 2848) checked088

end E1052Session9a73.Row841
