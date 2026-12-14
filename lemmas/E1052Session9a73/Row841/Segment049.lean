import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked049 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path049 (codeAt 1568) path050 (codeAt 1600) = true := by decide +kernel

theorem transition049 :
    R path049 (codeAt 1568) = R path050 (codeAt 1600) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path049 (codeAt 1568) path050 (codeAt 1600) checked049

end E1052Session9a73.Row841
