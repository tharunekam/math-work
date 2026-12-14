import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked067 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path067 (codeAt 2144) path068 (codeAt 2176) = true := by decide +kernel

theorem transition067 :
    R path067 (codeAt 2144) = R path068 (codeAt 2176) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path067 (codeAt 2144) path068 (codeAt 2176) checked067

end E1052Session9a73.Row841
