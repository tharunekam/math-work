import lemmas.E1052SessionA4gm.Row728.Checkpoints

/-! Exact full-field packed segment 27 for original row728.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row728

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked027 : checkPackedSegment WitegSingleExceptions.filter
    21893 53 .ordinary (2 ^ 47) 15
    Checkpoints.c027 Checkpoints.c028 = true := by
  decide +kernel

end E1052SessionA4gm.Row728
