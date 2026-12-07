module
public import RowSharedValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def check1_7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g7 rough7 mask1_7 = ⟨rough8, mask1_8, (-21522137 : ℤ), false⟩) := ⟨by decide +kernel⟩
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.check1_7
