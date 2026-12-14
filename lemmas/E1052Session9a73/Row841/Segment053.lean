import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked053 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path053 (codeAt 1696) path054 (codeAt 1728) = true := by decide +kernel

theorem transition053 :
    R path053 (codeAt 1696) = R path054 (codeAt 1728) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path053 (codeAt 1696) path054 (codeAt 1728) checked053

end E1052Session9a73.Row841
