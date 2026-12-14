import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked075 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path075 (codeAt 2400) path076 (codeAt 2432) = true := by decide +kernel

theorem transition075 :
    R path075 (codeAt 2400) = R path076 (codeAt 2432) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path075 (codeAt 2400) path076 (codeAt 2432) checked075

end E1052Session9a73.Row841
