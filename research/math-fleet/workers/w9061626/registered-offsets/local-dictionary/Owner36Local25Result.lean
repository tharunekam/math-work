import Owner36LookupBlocks
import Owner36Local25Data

namespace A325480Modular.AnchorCertificate
local instance : LookupSource :=
  ⟨Certificate25Offset0.Owner36FullChecks.packedOracle, Certificate25Offset0.Owner36FullChecks.allAuthentic⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem localOffset25 : Covered 25 0 1 :=
  block_of (code := 0x639504873cf3cf23b2b) (by decide +kernel)

#print axioms localOffset25
end A325480Modular.AnchorCertificate
