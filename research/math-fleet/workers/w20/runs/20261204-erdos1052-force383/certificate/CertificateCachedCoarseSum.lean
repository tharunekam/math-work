import Mathlib

/- UNCOMPILED HYBRID PRODUCER. The existing validated price table is reused
rather than duplicated. On a cache hit the exact refined price is available
without scanning; a miss uses the coarse charge and performs no parent scan. -/
namespace FleetCertificate.SharedPrice

def cacheCoarseIncrement (bad : ℕ → Bool) (t : PriceTree) (N m q : ℕ) : ℕ :=
  let singleton := match query q N t with
    | some v => v - scale
    | none => ceilDiv (2 * scale) (dyadicFloor bad q N - 1)
  max singleton (ceilDiv scale (linearLower N m q - 1))

def cacheCoarseSumLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (cacheCoarseIncrement bad t s.lower m)).sum
  let P := roundedPure bad s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

end FleetCertificate.SharedPrice
