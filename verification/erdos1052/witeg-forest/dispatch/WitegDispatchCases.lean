prelude
import WitegTreeTraversal

namespace WitegDispatchCases
open WitegTreeTraversal

def accepted {S : Type} (D : Decision S) (Q : S→Prop) : Prop :=
    match D with
    | .lower | .upper => False
    | .cutoff => True
    | .children cs => none ∈ cs ∨ ∃t,some t∈cs ∧ Q t

theorem preserves {S : Type} (D : Decision S) (Q : S→Prop)
    (states : D=.cutoff ∨ ∃cs, D=.children cs)
    (child : ∀cs, D=.children cs → ∃t,some t∈cs ∧ Q t) :
    accepted D Q := by
  cases D with
  | lower => rcases states with e | ⟨_,e⟩ <;> cases e
  | upper => rcases states with e | ⟨_,e⟩ <;> cases e
  | cutoff => trivial
  | children cs => exact Or.inr (child cs rfl)
theorem closed {S : Type} (f : S→Decision S) (Q : S→Prop)
    (leaf : ∀s,Q s→ f s=.cutoff ∨ ∃cs, f s=.children cs)
    (branch : ∀s,Q s→ ∀cs, f s=.children cs → ∃t,some t∈cs ∧ Q t)
    (depth : Nat) (start : S) (zero : (visit f depth start).unresolved=0) : ¬Q start :=
  WitegTreeTraversal.excludes f Q (fun s hs => preserves (f s) Q (leaf s hs) (branch s hs)) depth start zero

#print axioms closed
#print axioms preserves
end WitegDispatchCases
