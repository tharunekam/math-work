import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked005 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) = true := by decide +kernel

theorem transition005 :
    R path005 (codeAt 160) = R path006 (codeAt 192) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) checked005

end E1052Session9a73.Row692
