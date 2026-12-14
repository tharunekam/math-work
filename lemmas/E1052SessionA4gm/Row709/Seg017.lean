import lemmas.E1052SessionA4gm.Row709.Checkpoints

/-! Exact full-field packed segment 17 for original row709.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row709

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked017 : checkPackedSegment WitegSingleExceptions.filter
    10993 53 .ordinary (2 ^ 47) 32
    Checkpoints.c017 Checkpoints.c018 = true := by
  decide +kernel

end E1052SessionA4gm.Row709
