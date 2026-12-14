import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked001 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) = true := by decide +kernel

theorem transition001 :
    R path001 (codeAt 32) = R path002 (codeAt 64) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) checked001

end E1052Session9a73.Row841
