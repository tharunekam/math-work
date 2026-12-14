import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked020 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path020 (codeAt 640) path021 (codeAt 672) = true := by decide +kernel

theorem transition020 :
    R path020 (codeAt 640) = R path021 (codeAt 672) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path020 (codeAt 640) path021 (codeAt 672) checked020

end E1052Session9a73.Row841
