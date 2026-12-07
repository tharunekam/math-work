import Init
namespace MathFleet.W406.CheckedResidualFactor
private def guardedResidual (baseline : Nat → Bool) (proposal : Nat → Option Nat) (q : Nat) : Bool :=
  match proposal q with
  | none => baseline q
  | some d => decide (1<d ∧ d<q ∧ q%d=0)

private theorem guardedResidual_sound {baseline : Nat → Bool} {proposal : Nat → Option Nat} {q : Nat}
    (h : guardedResidual baseline proposal q = true) :
    baseline q = true ∨ ∃ d, 1<d ∧ d<q ∧ q%d=0 := by
  unfold guardedResidual at h
  split at h
  · exact Or.inl h
  · exact Or.inr ⟨_,of_decide_eq_true h⟩


#print axioms guardedResidual_sound
end MathFleet.W406.CheckedResidualFactor
