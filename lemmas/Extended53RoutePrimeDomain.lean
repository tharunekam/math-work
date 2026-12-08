prelude
import Extended53RouteSeedBridge
import Extended53OrdinaryPart0
import Extended53OrdinaryPart1
import Extended53OrdinaryPart2
import Extended53OrdinaryPart3

/-! The 263 canonical seed exclusions using certified primality at each local vertex. -/
namespace Extended53RoutePrimeDomain
open Extended53Routes Level18RouteRows Extended53OrdinaryRows Extended53RoutePrimeSupport Level18RouteCriterion

set_option maxRecDepth 16000

private theorem ordinarySection0 : Covered section0 :=
  (appendRows (appendRows (appendRows (appendRows (appendRows ordinary0 ordinary1) ordinary2) ordinary3) ordinary4) ordinary5)

private theorem ordinarySection1 : Covered section1 :=
  (appendRows (appendRows (appendRows (appendRows (appendRows ordinary6 ordinary7) ordinary8) ordinary9) ordinary10) ordinary11)

private theorem ordinarySection2 : Covered section2 :=
  (appendRows (appendRows (appendRows (appendRows (appendRows ordinary12 ordinary13) ordinary14) ordinary15) ordinary16) ordinary17)

private theorem ordinarySection3 : Covered section3 :=
  (appendRows (appendRows (appendRows ordinary18 ordinary19) ordinary20) ordinary21)

theorem ordinary : Covered rows :=
  (appendRows (appendRows (appendRows ordinarySection0 ordinarySection1) ordinarySection2) ordinarySection3)

/-- Every canonical row is excluded using only its seed-forcing and successor-divisibility laws. -/
theorem exclusions {P : Nat → Prop} (rules : Rules Ordinary P) (e : Nat)
    (force : ∀ (d q : Nat), Ordinary q → q ∣ 53 ^ (262144 * d) + 1 →
      e % (2 * (262144 * d)) = 262144 * d → P q) {d q : Nat}
    (entry : (d, q) ∈ ExtendedSeed53.seeds) : e % (2 * (262144 * d)) ≠ 262144 * d :=
  Extended53RouteSeedBridge.excludes rules ordinary e force entry

end Extended53RoutePrimeDomain
