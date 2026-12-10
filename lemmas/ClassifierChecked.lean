import Std

/-!
Existential certificates let a search tactic select its next action during
elaboration. The kernel verifies the selected transition and both successor
proofs. The tactic's search strategy is absent from the theorem assumptions.
-/

namespace Cage70.Checked

universe u v

def HasCertificate {Certificate : Type u} {State : Type v}
    (checker : Certificate → State → Bool) (state : State) : Prop :=
  ∃ certificate, checker certificate state = true

/-- A checked binary transition combines two existential certificates. -/
theorem combine {Certificate : Type u} {State : Type v}
    {checker : Certificate → State → Bool}
    {state yesState noState : State}
    (construct : Certificate → Certificate → Certificate)
    (step : ∀ yes no,
      checker (construct yes no) state =
        (checker yes yesState && checker no noState))
    (yes : HasCertificate checker yesState)
    (no : HasCertificate checker noState) :
    HasCertificate checker state := by
  obtain ⟨yesCertificate, yesChecked⟩ := yes
  obtain ⟨noCertificate, noChecked⟩ := no
  refine ⟨construct yesCertificate noCertificate, ?_⟩
  simpa only [yesChecked, noChecked, Bool.and_self] using step yesCertificate noCertificate

end Cage70.Checked

#print axioms Cage70.Checked.combine
