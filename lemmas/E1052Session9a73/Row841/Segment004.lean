import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked004 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) = true := by decide +kernel

theorem transition004 :
    R path004 (codeAt 128) = R path005 (codeAt 160) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) checked004

end E1052Session9a73.Row841
