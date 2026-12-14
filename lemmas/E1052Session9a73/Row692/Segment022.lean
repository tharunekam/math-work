import lemmas.E1052Session9a73.Row692.Checkpoints

namespace E1052Session9a73.Row692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked022 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 17041 53 .sixHoles cut 28 root
    path022 (codeAt 704) path023 (codeAt 732) = true := by decide +kernel

theorem transition022 :
    R path022 (codeAt 704) = R path023 (codeAt 732) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 17041 53 .sixHoles cut 28 root
    path022 (codeAt 704) path023 (codeAt 732) checked022

end E1052Session9a73.Row692
