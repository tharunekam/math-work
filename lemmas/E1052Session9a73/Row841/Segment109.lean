import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked109 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path109 (codeAt 3488) path110 (codeAt 3520) = true := by decide +kernel

theorem transition109 :
    R path109 (codeAt 3488) = R path110 (codeAt 3520) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path109 (codeAt 3488) path110 (codeAt 3520) checked109

end E1052Session9a73.Row841
