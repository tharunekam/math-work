import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked038 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path038 (codeAt 1216) path039 (codeAt 1248) = true := by decide +kernel

theorem transition038 :
    R path038 (codeAt 1216) = R path039 (codeAt 1248) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path038 (codeAt 1216) path039 (codeAt 1248) checked038

end E1052Session9a73.Row841
