import Std

namespace ExactCoverTrace

/-- Every branch chooses a fresh required slot. Every legal option has a child.
The empty list of options closes a leaf without any additional assumption. -/
inductive Refutation {Slot Row : Type} (required : Slot → Bool)
    (hits : Row → Slot → Bool) (options : List Row → Slot → List Row) :
    List Row → Prop where
  | branch (picked : List Row) (f : Slot)
      (needed : required f = true) (fresh : picked.all (fun r => !hits r f) = true)
      (children : ∀ r, r ∈ options picked f → Refutation required hits options (r :: picked)) :
      Refutation required hits options picked

/-- Completeness of the *local* options is the sole problem-specific premise.
It suffices that some row of each hypothetical exact cover is included. -/
theorem refutes {Slot Row : Type} {required : Slot → Bool}
    {hits : Row → Slot → Bool} {options : List Row → Slot → List Row}
    {selected : Row → Prop}
    (extend : ∀ picked f, required f = true → picked.all (fun r => !hits r f) = true →
      (∀ r, r ∈ picked → selected r) → ∃ r, r ∈ options picked f ∧ selected r)
    {picked : List Row} (refutation : Refutation required hits options picked) :
    ¬ (∀ r, r ∈ picked → selected r) := by
  induction refutation with
  | branch picked f needed fresh children ih =>
    intro hp
    obtain ⟨r, hr, hs⟩ := extend picked f needed fresh hp
    apply ih r hr
    intro x hx
    rcases List.mem_cons.mp hx with heq | hmem
    · subst x
      exact hs
    · exact hp x hmem

end ExactCoverTrace
