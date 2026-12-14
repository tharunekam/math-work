import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked108 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path108 (codeAt 3456) path109 (codeAt 3488) = true := by decide +kernel

theorem transition108 :
    R path108 (codeAt 3456) = R path109 (codeAt 3488) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path108 (codeAt 3456) path109 (codeAt 3488) checked108

end E1052Session9a73.Row841
