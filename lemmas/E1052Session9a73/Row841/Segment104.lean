import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked104 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path104 (codeAt 3328) path105 (codeAt 3360) = true := by decide +kernel

theorem transition104 :
    R path104 (codeAt 3328) = R path105 (codeAt 3360) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path104 (codeAt 3328) path105 (codeAt 3360) checked104

end E1052Session9a73.Row841
