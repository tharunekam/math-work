import Raw48
import Objective48

namespace MO316208Lift

/-- The two finite computed certificate verifications imply the exact original statement. -/
theorem checked_objective48 {start : Nat} (seeds : Nat → List Nat) (data : Fin 48 → RawOrbit)
    (baseCheck : checkPrefix start seeds=true)
    (orbitCheck : (List.finRange 48).all (fun r => (data r).check (start+r.val))=true) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 :=
  all_finite seeds data baseCheck orbitCheck

#print axioms checked_objective48

end MO316208Lift
