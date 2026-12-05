module

prelude
public import CorePrefix
public import TrialMillion
public import CoverMillion

@[expose] public section
namespace A154258.Bits.Cert1000000.Basis

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem core_million (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 1000000) : Core.Represents n := by
  exact Core.represents_of_certificate (P := P) (qs := 1001) (B := 1000000) (rows := rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) checked_cover lo hi

end A154258.Bits.Cert1000000.Basis

#print axioms A154258.Bits.Cert1000000.Basis.core_million
