import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked003 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) = true := by decide +kernel

theorem transition003 :
    R path003 (codeAt 96) = R path004 (codeAt 128) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) checked003

end E1052Session9a73.Row721
