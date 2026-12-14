import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked051 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path051 (codeAt 1632) path052 (codeAt 1664) = true := by decide +kernel

theorem transition051 :
    R path051 (codeAt 1632) = R path052 (codeAt 1664) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path051 (codeAt 1632) path052 (codeAt 1664) checked051

end E1052Session9a73.Row841
