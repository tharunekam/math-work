import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked028 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path028 (codeAt 896) path029 (codeAt 928) = true := by decide +kernel

theorem transition028 :
    R path028 (codeAt 896) = R path029 (codeAt 928) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path028 (codeAt 896) path029 (codeAt 928) checked028

end E1052Session9a73.Row841
