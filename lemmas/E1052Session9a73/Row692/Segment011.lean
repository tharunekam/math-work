import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked011 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path011 (codeAt 352) path012 (codeAt 384) = true := by decide +kernel

theorem transition011 :
    R path011 (codeAt 352) = R path012 (codeAt 384) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 32 root
    path011 (codeAt 352) path012 (codeAt 384) checked011

end E1052Session9a73.Row692
