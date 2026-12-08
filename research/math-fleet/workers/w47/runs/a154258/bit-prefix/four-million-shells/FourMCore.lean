module

prelude
public import CorePrefix
public import FourMFactorCheck
public import FourMCover

@[expose] public section
namespace A154258.Bits.Cert4004000.Basis

set_option maxRecDepth 4004000
set_option maxHeartbeats 0

theorem core_four_million_shells (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 4004000) : Core.Represents n := by
  exact Core.represents_of_certificate (P := P) (qs := 2001) (B := 4004000) (rows := rows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checked_factors (by decide +kernel) checked_cover lo hi

end A154258.Bits.Cert4004000.Basis

#print axioms A154258.Bits.Cert4004000.Basis.core_four_million_shells
