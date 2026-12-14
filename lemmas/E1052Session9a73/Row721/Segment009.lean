import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked009 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path009 (codeAt 288) path010 (codeAt 320) = true := by decide +kernel

theorem transition009 :
    R path009 (codeAt 288) = R path010 (codeAt 320) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path009 (codeAt 288) path010 (codeAt 320) checked009

end E1052Session9a73.Row721
