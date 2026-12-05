import RayP00
import RayP01
import RayP02
import RayP03
import RayPolicyCoverage

namespace VegaRayPolicies
private theorem firstFour : ∀ p : Fin 4, verify p.val = true :=
  @Fin.cases 3 (fun j : Fin 4 => verify (Nat.add j.val 0) = true) pivot0
    (@Fin.cases 2 (fun j : Fin 3 => verify (Nat.add j.val 1) = true) pivot1
      (@Fin.cases 1 (fun j : Fin 2 => verify (Nat.add j.val 2) = true) pivot2
        (@Fin.cases 0 (fun j : Fin 1 => verify (Nat.add j.val 3) = true) pivot3
          (fun q : Fin 0 => q.elim0))))

theorem first_four_original_policies (p : Fin 4) (full : Nat → Bool) :
    leaf (follow p.val full 13 0 empty) p.val = true := every_full_set p.val full (firstFour p)
end VegaRayPolicies
#print axioms VegaRayPolicies.first_four_original_policies
