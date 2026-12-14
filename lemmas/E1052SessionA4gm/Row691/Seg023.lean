import lemmas.E1052SessionA4gm.Row691.Checkpoints

/-! Exact full-field packed segment 23 for original row691.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row691

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked023 : checkPackedSegment WitegSingleExceptions.filter
    18341 53 .ordinary (2 ^ 52) 1
    Checkpoints.c023 Checkpoints.c024 = true := by
  decide +kernel

end E1052SessionA4gm.Row691
