import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked002 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) = true := by decide +kernel

theorem transition002 :
    R path002 (codeAt 64) = R path003 (codeAt 96) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) checked002

end E1052Session9a73.Row721
