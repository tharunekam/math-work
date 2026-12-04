import ObjectiveCore
import OMAStatements.S_mo_316208

namespace MO316208Lift

theorem naturalSum_eq_official (xs : List Nat) :
    naturalSum xs = OMA.S_mo_316208.adjSum xs := rfl

/-- Conditional reduction to the actual MathOverflow statement using 48 base orbits. -/
theorem objective48 {start : Nat}
    (small : ∀ n : Nat, 7<n → n<start →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0)
    (orbits : ∀ r : Fin 48, OrbitCertificate (start+r.val)) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 :=
  all_witnesses small orbits

#print axioms naturalSum_eq_official
#print axioms objective48

end MO316208Lift
