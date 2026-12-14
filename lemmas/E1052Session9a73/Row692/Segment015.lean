import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked015 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path015 (codeAt 480) path016 (codeAt 512) = true := by decide +kernel

theorem transition015 :
    R path015 (codeAt 480) = R path016 (codeAt 512) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path015 (codeAt 480) path016 (codeAt 512) checked015

end E1052Session9a73.Row692
