module
public import Micro1_3Values

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def unit2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes2 r2 m2 = ⟨r3, m3, (-49310489 : Int), false⟩) := ⟨by decide +kernel⟩
end Micro1_3
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.Micro1_3.unit2
