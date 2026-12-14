import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked021 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path021 (codeAt 672) path022 (codeAt 704) = true := by decide +kernel

theorem transition021 :
    R path021 (codeAt 672) = R path022 (codeAt 704) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path021 (codeAt 672) path022 (codeAt 704) checked021

end E1052Session9a73.Row716
