import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked027 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path027 (codeAt 864) path028 (codeAt 896) = true := by decide +kernel

theorem transition027 :
    R path027 (codeAt 864) = R path028 (codeAt 896) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path027 (codeAt 864) path028 (codeAt 896) checked027

end E1052Session9a73.Row841
