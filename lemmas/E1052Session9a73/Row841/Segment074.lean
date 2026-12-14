import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked074 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path074 (codeAt 2368) path075 (codeAt 2400) = true := by decide +kernel

theorem transition074 :
    R path074 (codeAt 2368) = R path075 (codeAt 2400) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path074 (codeAt 2368) path075 (codeAt 2400) checked074

end E1052Session9a73.Row841
