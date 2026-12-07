import W9061584.SearchData

namespace W9061584.Search

/-- The largest mandatory exponent of two witnessed by the coarse size bound. -/
def twoIndex (lo m top : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if top < lo^(2*m-(j+1)+1) then j+1 else twoIndex lo m top j

def twoStretch (lo m top : ℕ) : ℕ :=
  if lo ≤ 1 then 1 else 2^(twoIndex lo m top m)

/-- Use the larger congruence modulus when the reduced multiplier remains a unit. -/
def liftedSigma (a s g lo m top : ℕ) : ℕ :=
  let b := twoStretch lo m top
  if Nat.gcd (s*b) (2*a) = g then s*b else s

end W9061584.Search
