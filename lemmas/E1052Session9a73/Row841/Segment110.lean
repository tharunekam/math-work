import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked110 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path110 (codeAt 3520) path111 (codeAt 3552) = true := by decide +kernel

theorem transition110 :
    R path110 (codeAt 3520) = R path111 (codeAt 3552) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path110 (codeAt 3520) path111 (codeAt 3552) checked110

end E1052Session9a73.Row841
