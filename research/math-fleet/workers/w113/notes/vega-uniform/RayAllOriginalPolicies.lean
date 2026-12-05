import RayP00
import RayP01
import RayP02
import RayP03
import RayP04
import RayP05
import RayP06
import RayP07
import RayP08
import RayP09
import RayP10
import RayP11
import RayP12
import RayPolicyCoverage

namespace VegaRayPolicies

/-- All thirteen choices of the fractional coordinate on the original cycle-481 path. -/
theorem all_pivots : ∀ p : Fin 13, verify p.val = true :=
  Fin.cases pivot0 (Fin.cases pivot1 (Fin.cases pivot2 (Fin.cases pivot3 (Fin.cases pivot4 (Fin.cases pivot5 (Fin.cases pivot6 (Fin.cases pivot7 (Fin.cases pivot8 (Fin.cases pivot9 (Fin.cases pivot10 (Fin.cases pivot11 (Fin.cases pivot12 (fun q => q.elim0)))))))))))))

/-- Every full-set choice has the checked interval and quadratic bounds at its pivot. -/
theorem all_original_policy_checks (p : Fin 13) (full : Nat → Bool) :
    leaf (follow p.val full 13 0 empty) p.val = true :=
  every_full_set p.val full (all_pivots p)

end VegaRayPolicies
#print axioms VegaRayPolicies.all_pivots
#print axioms VegaRayPolicies.all_original_policy_checks
