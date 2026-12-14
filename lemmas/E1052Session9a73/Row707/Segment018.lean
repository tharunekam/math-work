import lemmas.E1052Session9a73.Row707.Checkpoints

namespace E1052Session9a73.Row707

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked018 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) = true := by decide +kernel

theorem transition018 :
    R path018 (codeAt 576) = R path019 (codeAt 608) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) checked018

end E1052Session9a73.Row707
