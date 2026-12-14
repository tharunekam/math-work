import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked040 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path040 (codeAt 1280) path041 (codeAt 1312) = true := by decide +kernel

theorem transition040 :
    R path040 (codeAt 1280) = R path041 (codeAt 1312) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path040 (codeAt 1280) path041 (codeAt 1312) checked040

end E1052Session9a73.Row841
