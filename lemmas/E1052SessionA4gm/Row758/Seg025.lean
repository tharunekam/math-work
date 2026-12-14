import lemmas.E1052SessionA4gm.Row758.Checkpoints

/-! Exact full-field packed segment 25 for original row758.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row758

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked025 : checkPackedSegment WitegSingleExceptions.filter
    9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c025 Checkpoints.c026 = true := by
  decide +kernel

end E1052SessionA4gm.Row758
