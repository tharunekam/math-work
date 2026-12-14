import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked010 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path010 (codeAt 320) path011 (codeAt 352) = true := by decide +kernel

theorem transition010 :
    R path010 (codeAt 320) = R path011 (codeAt 352) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 32 root
    path010 (codeAt 320) path011 (codeAt 352) checked010

end E1052Session9a73.Row721
