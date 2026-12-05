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

private theorem all_thirteen_indices (P : Nat → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    : ∀ p : Fin 13, P p.val :=
  (@Fin.cases 12 (fun j : Fin 13 => P (Nat.add j.val 0)) h0
    (@Fin.cases 11 (fun j : Fin 12 => P (Nat.add j.val 1)) h1
    (@Fin.cases 10 (fun j : Fin 11 => P (Nat.add j.val 2)) h2
    (@Fin.cases 9 (fun j : Fin 10 => P (Nat.add j.val 3)) h3
    (@Fin.cases 8 (fun j : Fin 9 => P (Nat.add j.val 4)) h4
    (@Fin.cases 7 (fun j : Fin 8 => P (Nat.add j.val 5)) h5
    (@Fin.cases 6 (fun j : Fin 7 => P (Nat.add j.val 6)) h6
    (@Fin.cases 5 (fun j : Fin 6 => P (Nat.add j.val 7)) h7
    (@Fin.cases 4 (fun j : Fin 5 => P (Nat.add j.val 8)) h8
    (@Fin.cases 3 (fun j : Fin 4 => P (Nat.add j.val 9)) h9
    (@Fin.cases 2 (fun j : Fin 3 => P (Nat.add j.val 10)) h10
    (@Fin.cases 1 (fun j : Fin 2 => P (Nat.add j.val 11)) h11
    (@Fin.cases 0 (fun j : Fin 1 => P (Nat.add j.val 12)) h12
    (fun q : Fin 0 => q.elim0))))))))))))))

/-- All thirteen choices of the fractional coordinate on the original cycle-481 path. -/
theorem all_pivots : ∀ p : Fin 13, verify p.val = true :=
  all_thirteen_indices (fun i => verify i = true)
    pivot0 pivot1 pivot2 pivot3 pivot4 pivot5 pivot6 pivot7 pivot8 pivot9 pivot10 pivot11 pivot12

/-- Every full-set choice has the checked interval and quadratic bounds at its pivot. -/
theorem all_original_policy_checks (p : Fin 13) (full : Nat → Bool) :
    leaf (follow p.val full 13 0 empty) p.val = true :=
  every_full_set p.val full (all_pivots p)

end VegaRayPolicies
#print axioms VegaRayPolicies.all_pivots
#print axioms VegaRayPolicies.all_original_policy_checks
