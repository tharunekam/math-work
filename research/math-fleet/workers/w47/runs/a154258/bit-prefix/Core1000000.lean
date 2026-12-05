module

prelude
public import CorePrefix
public import BitData1000000

public section
namespace A154258.Bits.Cert1000000

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem core_prefix (n : Nat) (hn : 5 ≤ n) (hB : n ≤ 1000000) : Core.Represents n := by
  exact Core.represents_of_certificate (P := P) (qs := 1001) (B := 1000000) (rows := rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) checked_cover hn hB

end A154258.Bits.Cert1000000

#print axioms A154258.Bits.Cert1000000.core_prefix
