prelude
import Level18W154Finite

/-! Check the two-certificate transport against the published multiplier list. -/
open Level18W154Transfer
example {F : PathTest} {E : Nat → Prop} {e : Nat} (eqs : PathEquations F)
    (laws : Implications F E e) (elig : ∀ p, Extended53RoutePrimeSupport.Ordinary p → E p) :
    ∀ d ∈ Extended53CanonicalDivisors.forbidden, e % (2*(262144*d)) ≠ 262144*d :=
  Level18W154Finite.exclusions eqs laws elig
#print axioms Level18W154Finite.exclusions
