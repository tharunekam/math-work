import lemmas.E1052SessionA4gm.Row696.Checkpoints

/-! Exact full-field packed segment 23 for original row696.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked023 : checkPackedSegment WitegSingleExceptions.filter
    18593 53 .ordinary (2 ^ 47) 32
    Checkpoints.c023 Checkpoints.c024 = true := by
  decide +kernel

end E1052SessionA4gm.Row696
