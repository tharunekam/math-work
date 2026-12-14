import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked101 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path101 (codeAt 3232) path102 (codeAt 3264) = true := by decide +kernel

theorem transition101 :
    R path101 (codeAt 3232) = R path102 (codeAt 3264) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path101 (codeAt 3232) path102 (codeAt 3264) checked101

end E1052Session9a73.Row841
