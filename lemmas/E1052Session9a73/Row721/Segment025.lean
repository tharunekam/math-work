import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked025 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path025 (codeAt 800) path026 (codeAt 832) = true := by decide +kernel

theorem transition025 :
    R path025 (codeAt 800) = R path026 (codeAt 832) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path025 (codeAt 800) path026 (codeAt 832) checked025

end E1052Session9a73.Row721
