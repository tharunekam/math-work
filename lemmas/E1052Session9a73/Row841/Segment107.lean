import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked107 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path107 (codeAt 3424) path108 (codeAt 3456) = true := by decide +kernel

theorem transition107 :
    R path107 (codeAt 3424) = R path108 (codeAt 3456) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path107 (codeAt 3424) path108 (codeAt 3456) checked107

end E1052Session9a73.Row841
