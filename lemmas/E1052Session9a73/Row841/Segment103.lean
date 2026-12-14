import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked103 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path103 (codeAt 3296) path104 (codeAt 3328) = true := by decide +kernel

theorem transition103 :
    R path103 (codeAt 3296) = R path104 (codeAt 3328) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path103 (codeAt 3296) path104 (codeAt 3328) checked103

end E1052Session9a73.Row841
