import lemmas.E1052SessionA4gm.Row691.Checkpoints

/-! Exact full-field packed segment 14 for original row691.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row691

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked014 : checkPackedSegment WitegSingleExceptions.filter
    18341 53 .ordinary (2 ^ 52) 32
    Checkpoints.c014 Checkpoints.c015 = true := by
  decide +kernel

end E1052SessionA4gm.Row691
