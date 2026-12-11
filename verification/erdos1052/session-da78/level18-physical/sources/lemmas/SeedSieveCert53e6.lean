import SeedSieveData53e6

/-! The kernel evaluates every successor-prime certificate against the exclusions already proved. -/

namespace SeedSuccessorSieve53e6

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem certificate_verified : certify [] steps5000 = true := by decide +kernel

end SeedSuccessorSieve53e6
