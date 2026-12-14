import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked062 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path062 (codeAt 1984) path063 (codeAt 2016) = true := by decide +kernel

theorem transition062 :
    R path062 (codeAt 1984) = R path063 (codeAt 2016) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path062 (codeAt 1984) path063 (codeAt 2016) checked062

end E1052Session9a73.Row841
