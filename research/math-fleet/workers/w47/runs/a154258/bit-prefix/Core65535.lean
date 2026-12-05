module

prelude
public import CorePrefix
public import BitData65535

public section
namespace A154258.Bits.Cert65535

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem core_prefix (n : Nat) (hn : 5 ≤ n) (hB : n ≤ 65535) : Core.Represents n := by
  exact Core.represents_of_certificate (P := P) (qs := 256) (B := 65535) (rows := rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) checked_cover hn hB

end A154258.Bits.Cert65535

#print axioms A154258.Bits.Cert65535.core_prefix
