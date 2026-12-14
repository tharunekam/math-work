import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked111 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path111 (codeAt 3552) path112 (codeAt 3584) = true := by decide +kernel

theorem transition111 :
    R path111 (codeAt 3552) = R path112 (codeAt 3584) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path111 (codeAt 3552) path112 (codeAt 3584) checked111

end E1052Session9a73.Row841
