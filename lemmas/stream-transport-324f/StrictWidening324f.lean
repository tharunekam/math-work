import StreamWidening324f

namespace StreamRelabel324f
open WitegForest WitegPricesRun

private def rejectAll (_ _ : Nat) := false
private def unitPrice (_ : Nat) := Fraction.one
private def exampleConfig : Config := ⟨1,100,false,Fraction.one,[],Fraction.one,true⟩
private def exampleState : State := ⟨16,[3],⟨9,10⟩⟩

/-- Widening can strictly increase acceptance even on a one-command search. -/
theorem strict_widening_witness :
    Rel 2 8 ∧
    decode rejectAll unitPrice exampleConfig 1 exampleState 2 = none ∧
    decode rejectAll unitPrice exampleConfig 1 exampleState 8 = some 0 := by
  constructor
  · exact Rel.digit 2 (by decide) Rel.zero
  · decide +kernel

theorem success_converse_fails :
    ¬ (∀ (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config) (s : State)
        (a b : Nat), Rel a b → decode F price c 1 s b = some 0 →
          decode F price c 1 s a = some 0) := by
  intro converse
  have ⟨rel,old,new⟩ := strict_widening_witness
  have h := converse rejectAll unitPrice exampleConfig exampleState 2 8 rel new
  rw [old] at h
  contradiction

#print axioms strict_widening_witness
#print axioms success_converse_fails
end StreamRelabel324f
