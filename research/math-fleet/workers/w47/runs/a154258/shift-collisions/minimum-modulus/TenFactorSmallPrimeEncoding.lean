import TenFactorData

namespace A154258.TenFactorSmallPrimeEncoding

open TenFactorCertificate

/-- Positive profile references and explicit free pairs share one compact data array. -/
def part (code : Nat) : Finset Nat :=
  if code = 0 then ∅
  else if code < 4096 then masks (code - 1)
  else
    let packed := code - 4096
    if packed / 256 = 0 then {packed % 256 - 1}
    else {packed % 256 - 1, packed / 256 - 1}

def choice (code : Nat) : Nat := code - 1

end A154258.TenFactorSmallPrimeEncoding
