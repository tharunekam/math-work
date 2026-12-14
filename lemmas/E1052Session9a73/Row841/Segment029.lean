import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked029 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path029 (codeAt 928) path030 (codeAt 960) = true := by decide +kernel

theorem transition029 :
    R path029 (codeAt 928) = R path030 (codeAt 960) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path029 (codeAt 928) path030 (codeAt 960) checked029

end E1052Session9a73.Row841
