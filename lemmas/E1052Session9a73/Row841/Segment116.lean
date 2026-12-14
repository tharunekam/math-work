import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked116 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) = true := by decide +kernel

theorem transition116 :
    R path116 (codeAt 3712) = R path117 (codeAt 3744) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) checked116

end E1052Session9a73.Row841
