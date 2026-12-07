module
public import Micro1_2Values

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def unit4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm primes4 r4 m4 = ⟨r5, m5, (-72849445 : Int), false⟩) := ⟨by decide +kernel⟩
end Micro1_2
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.Micro1_2.unit4
