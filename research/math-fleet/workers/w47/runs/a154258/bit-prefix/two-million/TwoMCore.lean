module

prelude
public import CorePrefix
public import TwoMFactorCheck
public import TwoMCover

@[expose] public section
namespace A154258.Bits.Cert2000000.Basis

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem core_two_million (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 2000000) : Core.Represents n := by
  exact Core.represents_of_certificate (P := P) (qs := 1415) (B := 2000000) (rows := rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) checked_cover lo hi

end A154258.Bits.Cert2000000.Basis

#print axioms A154258.Bits.Cert2000000.Basis.core_two_million
