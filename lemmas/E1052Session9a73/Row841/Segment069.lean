import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked069 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path069 (codeAt 2208) path070 (codeAt 2240) = true := by decide +kernel

theorem transition069 :
    R path069 (codeAt 2208) = R path070 (codeAt 2240) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path069 (codeAt 2208) path070 (codeAt 2240) checked069

end E1052Session9a73.Row841
