module
public import RowSharedValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def check0_5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g5 rough5 mask0_5 = ⟨rough6, mask0_6, (-182363768 : ℤ), false⟩) := ⟨by decide +kernel⟩
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.check0_5
