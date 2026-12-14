import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked113 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path113 (codeAt 3616) path114 (codeAt 3648) = true := by decide +kernel

theorem transition113 :
    R path113 (codeAt 3616) = R path114 (codeAt 3648) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path113 (codeAt 3616) path114 (codeAt 3648) checked113

end E1052Session9a73.Row841
