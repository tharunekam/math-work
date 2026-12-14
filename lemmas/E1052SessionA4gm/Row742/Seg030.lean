import lemmas.E1052SessionA4gm.Row742.Checkpoints

/-! Exact full-field packed segment 30 for original row742.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row742

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked030 : checkPackedSegment WitegSingleExceptions.filter
    4957 53 .ordinary (2 ^ 51) 31
    Checkpoints.c030 Checkpoints.c031 = true := by
  decide +kernel

end E1052SessionA4gm.Row742
