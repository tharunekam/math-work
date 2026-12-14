import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked118 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) = true := by decide +kernel

theorem transition118 :
    R path118 (codeAt 3776) = R path119 (codeAt 3808) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) checked118

end E1052Session9a73.Row841
