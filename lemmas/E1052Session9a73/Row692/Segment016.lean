import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked016 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path016 (codeAt 512) path017 (codeAt 544) = true := by decide +kernel

theorem transition016 :
    R path016 (codeAt 512) = R path017 (codeAt 544) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path016 (codeAt 512) path017 (codeAt 544) checked016

end E1052Session9a73.Row692
