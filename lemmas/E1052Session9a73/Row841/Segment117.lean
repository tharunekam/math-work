import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked117 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) = true := by decide +kernel

theorem transition117 :
    R path117 (codeAt 3744) = R path118 (codeAt 3776) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) checked117

end E1052Session9a73.Row841
