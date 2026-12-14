import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked000 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path000 (codeAt 0) path001 (codeAt 32) = true := by decide +kernel

theorem transition000 :
    R path000 (codeAt 0) = R path001 (codeAt 32) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path000 (codeAt 0) path001 (codeAt 32) checked000

end E1052Session9a73.Row716
