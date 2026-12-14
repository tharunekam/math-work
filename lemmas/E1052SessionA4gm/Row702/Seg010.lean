import lemmas.E1052SessionA4gm.Row702.Checkpoints

/-! Exact full-field packed segment 10 for original row702.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row702

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked010 : checkPackedSegment WitegSingleExceptions.filter
    13697 53 .ordinary (2 ^ 49) 32
    Checkpoints.c010 Checkpoints.c011 = true := by
  decide +kernel

end E1052SessionA4gm.Row702
