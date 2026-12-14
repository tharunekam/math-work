import lemmas.E1052SessionA4gm.Row729.Checkpoints

/-! Exact full-field packed segment 16 for original row729.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row729

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked016 : checkPackedSegment WitegSingleExceptions.filter
    7537 53 .ordinary (2 ^ 49) 32
    Checkpoints.c016 Checkpoints.c017 = true := by
  decide +kernel

end E1052SessionA4gm.Row729
