import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked018 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) = true := by decide +kernel

theorem transition018 :
    R path018 (codeAt 576) = R path019 (codeAt 608) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path018 (codeAt 576) path019 (codeAt 608) checked018

end E1052Session9a73.Row841
