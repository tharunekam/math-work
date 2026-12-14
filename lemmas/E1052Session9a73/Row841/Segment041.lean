import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked041 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path041 (codeAt 1312) path042 (codeAt 1344) = true := by decide +kernel

theorem transition041 :
    R path041 (codeAt 1312) = R path042 (codeAt 1344) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path041 (codeAt 1312) path042 (codeAt 1344) checked041

end E1052Session9a73.Row841
