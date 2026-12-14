import lemmas.E1052Session9a73.Row707.Checkpoints

namespace E1052Session9a73.Row707

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked004 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) = true := by decide +kernel

theorem transition004 :
    R path004 (codeAt 128) = R path005 (codeAt 160) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) checked004

end E1052Session9a73.Row707
