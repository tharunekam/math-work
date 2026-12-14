import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked043 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path043 (codeAt 1376) path044 (codeAt 1408) = true := by decide +kernel

theorem transition043 :
    R path043 (codeAt 1376) = R path044 (codeAt 1408) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path043 (codeAt 1376) path044 (codeAt 1408) checked043

end E1052Session9a73.Row841
