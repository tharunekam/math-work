import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked076 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path076 (codeAt 2432) path077 (codeAt 2464) = true := by decide +kernel

theorem transition076 :
    R path076 (codeAt 2432) = R path077 (codeAt 2464) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path076 (codeAt 2432) path077 (codeAt 2464) checked076

end E1052Session9a73.Row841
