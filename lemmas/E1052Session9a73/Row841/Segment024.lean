import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked024 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) = true := by decide +kernel

theorem transition024 :
    R path024 (codeAt 768) = R path025 (codeAt 800) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path024 (codeAt 768) path025 (codeAt 800) checked024

end E1052Session9a73.Row841
