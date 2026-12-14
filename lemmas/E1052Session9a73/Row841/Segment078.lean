import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked078 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path078 (codeAt 2496) path079 (codeAt 2528) = true := by decide +kernel

theorem transition078 :
    R path078 (codeAt 2496) = R path079 (codeAt 2528) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path078 (codeAt 2496) path079 (codeAt 2528) checked078

end E1052Session9a73.Row841
