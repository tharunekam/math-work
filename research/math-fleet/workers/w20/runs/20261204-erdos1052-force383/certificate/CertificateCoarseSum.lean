import Mathlib

/- UNCOMPILED NUMERICAL ALTERNATIVE. Requires Core, Engine, Bounds, and Linear.
The singleton charge uses the dyadic floor and the generic reciprocal bound;
no parent candidate is scanned. Token increments are added, not rounded in a
product. A separate semantic proof justifies the cheaper comparison. -/
namespace FleetCertificate

def coarseSumIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (ceilDiv (2 * scale) (dyadicFloor composite q N - 1))
    (ceilDiv scale (linearLower N m q - 1))

def coarseSumTotal (composite : ℕ → Bool) (s : State) : ℕ :=
  (s.tokens.map (coarseSumIncrement composite s.lower (linearMinimum s.tokens))).sum

/-- If U is the sum of the S-scaled token increments, nonpure product ≤S/(S-U).
The extra numerator unit in (P+1) covers the fixed correction in State.need. -/
def leafOKCoarseSum (composite : ℕ → Bool) (s : State) : Bool :=
  let U := coarseSumTotal composite s
  let P := roundedPure composite s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

end FleetCertificate
