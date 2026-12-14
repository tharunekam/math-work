import lemmas.E1052SessionA4gm.Row741.Checkpoints

/-! Exact full-field packed segment 29 for original row741.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row741

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked029 : checkPackedSegment WitegSingleExceptions.filter
    18481 53 .ordinary (2 ^ 47) 30
    Checkpoints.c029 Checkpoints.c030 = true := by
  decide +kernel

end E1052SessionA4gm.Row741
