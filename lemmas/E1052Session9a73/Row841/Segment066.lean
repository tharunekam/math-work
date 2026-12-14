import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked066 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path066 (codeAt 2112) path067 (codeAt 2144) = true := by decide +kernel

theorem transition066 :
    R path066 (codeAt 2112) = R path067 (codeAt 2144) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path066 (codeAt 2112) path067 (codeAt 2144) checked066

end E1052Session9a73.Row841
