import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked024 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) = true := by decide +kernel

theorem transition024 :
    R path024 (codeAt 768) = R path025 (codeAt 800) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) checked024

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked025 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 30 root
    path025 (codeAt 800) path026 (codeAt 830) = true := by decide +kernel

theorem transition025 :
    R path025 (codeAt 800) = R path026 (codeAt 830) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 30 root
    path025 (codeAt 800) path026 (codeAt 830) checked025

end E1052Session9a73.Row716
