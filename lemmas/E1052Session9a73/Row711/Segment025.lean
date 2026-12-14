import lemmas.E1052Session9a73.Row711.Checkpoints

namespace E1052Session9a73.Row711

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked025 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 8573 53 .ordinary cut 5 root
    path025 (codeAt 800) path026 (codeAt 805) = true := by decide +kernel

theorem transition025 :
    R path025 (codeAt 800) = R path026 (codeAt 805) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 8573 53 .ordinary cut 5 root
    path025 (codeAt 800) path026 (codeAt 805) checked025

end E1052Session9a73.Row711
