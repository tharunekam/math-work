import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked119 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 29 root
    path119 (codeAt 3808) path120 (codeAt 3837) = true := by decide +kernel

theorem transition119 :
    R path119 (codeAt 3808) = R path120 (codeAt 3837) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 29 root
    path119 (codeAt 3808) path120 (codeAt 3837) checked119

end E1052Session9a73.Row841
