module
public import RowSharedValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def check1_0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g0 RLm (2^32768-1) = ⟨rough1, mask1_1, (-959076115 : ℤ), false⟩) := ⟨by decide +kernel⟩
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.check1_0
