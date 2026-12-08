import ConicExceptionalCore

namespace Erdos132.ConicFiber

/-- A conjunction of supplied, independently checked models, retaining the
actual model values in the proposition. -/
def provides {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ provides P xs

theorem provided {α : Type} (P : α → Prop) (xs : List α) (h : provides P xs) :
    ∀ x∈xs,P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x member
    rcases List.mem_cons.mp member with eq|tail
    · subst x
      exact h.1
    · exact ih h.2 x tail

end Erdos132.ConicFiber
#print axioms Erdos132.ConicFiber.provided
