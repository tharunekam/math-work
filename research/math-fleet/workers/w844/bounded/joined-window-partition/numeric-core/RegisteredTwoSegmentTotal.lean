module
public import RegisteredSegment0
public import RegisteredSegment1

@[expose] public section
local notation "ℤ" => Int
namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
theorem registered_total : Joined.run 32768 2 983040 = (-7005722071 : ℤ) := by
  change raw 983040 MLm RLm (2^32768-1) +
    (raw 1015808 MLm RLm (2^32768-1) + 0) = _
  rw [segment_983040, segment_1015808]
  decide
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.registered_total
