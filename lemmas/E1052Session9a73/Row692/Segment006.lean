import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked006 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) = true := by decide +kernel

theorem transition006 :
    R path006 (codeAt 192) = R path007 (codeAt 224) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) checked006

end E1052Session9a73.Row692
