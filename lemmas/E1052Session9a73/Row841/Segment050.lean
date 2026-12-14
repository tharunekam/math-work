import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked050 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path050 (codeAt 1600) path051 (codeAt 1632) = true := by decide +kernel

theorem transition050 :
    R path050 (codeAt 1600) = R path051 (codeAt 1632) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path050 (codeAt 1600) path051 (codeAt 1632) checked050

end E1052Session9a73.Row841
