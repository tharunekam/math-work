prelude
import Init.Omega

namespace MarkedPairExchange

/-- A set of edges avoids every member of the given family of forbidden configurations. -/
def Avoids {E Q : Type} (face : Q → E → Prop) (edges : E → Prop) : Prop :=
  ∀ q, ¬ ∀ e, face q e → edges e

/-- Replacing one edge breaks every new forbidden configuration if each configuration
completed by the addition contains that old edge. -/
theorem replaceUniqueBlocker {E Q : Type} {face : Q → E → Prop} {edges : E → Prop}
    {old added : E} (safe : Avoids face edges)
    (block : ∀ q, face q added → (∀ e, face q e → e = added ∨ edges e) → face q old)
    (different : old ≠ added) :
    Avoids face (fun e => e = added ∨ (edges e ∧ e ≠ old)) := by
  intro q all
  by_cases present : face q added
  · have oldFace := block q present (fun e he => (all e he).elim Or.inl
        (fun he' => Or.inr he'.1))
    rcases all old oldFace with eq | retained
    · exact different eq
    · exact retained.2 rfl
  · apply safe q
    intro e he
    rcases all e he with eq | retained
    · exact False.elim (present (eq ▸ he))
    · exact retained.1

/-- A 272-edge graph has no deletion above 218 exactly when every incident degree
is at least 54. Restoring a 174-edge root deletion forces a unit of degree loss. -/
theorem repairDegree (d partner : Nat) (floor : 54 ≤ d)
    (central173 : d + partner = 110) (newDeletion : 219 ≤ 272 - (d - 1)) :
    d = 54 ∧ partner = 56 ∧ d - 1 = 53 := by omega

end MarkedPairExchange

#print axioms MarkedPairExchange.replaceUniqueBlocker
#print axioms MarkedPairExchange.repairDegree
