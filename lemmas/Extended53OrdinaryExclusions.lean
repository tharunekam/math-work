prelude
import Extended53RoutePrimeDomain
import Extended53CanonicalDivisors

/-! Conditional exclusion on the exact original list of level-18 multipliers. -/
namespace Extended53OrdinaryExclusions

open Extended53RoutePrimeSupport Level18RouteCriterion

/-- The canonical 263 congruences follow from the four local supplier and seed-forcing laws. -/
theorem exclusions {P : Nat → Prop} (rules : Rules Ordinary P) (e : Nat)
    (force : ∀ (d q : Nat), Ordinary q → q ∣ 53 ^ (262144 * d) + 1 →
      e % (2 * (262144 * d)) = 262144 * d → P q) :
    ∀ d ∈ Extended53CanonicalDivisors.forbidden, e % (2 * (262144 * d)) ≠ 262144 * d :=
  Extended53CanonicalDivisors.by_divisor rules Extended53RoutePrimeDomain.ordinary e force

end Extended53OrdinaryExclusions
