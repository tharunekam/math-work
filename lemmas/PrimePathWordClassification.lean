prelude
import PrimePathWordEuler

namespace PrimePathWordClassification

open PrimePathWordEuler PrimePathEndpointWords

/-- Given the parameter classifier, the four Euler identities now determine
the complete multiplier word, even for words represented only by natural numbers. -/
theorem classify {L q : Nat} {ms : List Nat} (ok : admissible ms)
    (prime : terminalIsPrime (terminal (2*2^L-1) ms))
    (parameters :
      (let X := 2^L
       numerator (2*X-1) ms * (X^q+1) =
         denominator (2*X-1) ms * ((X+1)*X^(q-1))) →
      (L=1 ∧ (q=3 ∨ q=5 ∨ q=7)) ∨ (L=2 ∧ q=3)) :
    (let X := 2^L
     numerator (2*X-1) ms * (X^q+1) =
       denominator (2*X-1) ms * ((X+1)*X^(q-1))) ↔
      (L=1 ∧ ((q=3 ∧ ms=[]) ∨ (q=5 ∧ ms=[4]) ∨ (q=7 ∧ ms=[4,4]))) ∨
      (L=2 ∧ q=3 ∧ ms=[2]) := by
  constructor
  · intro id
    rcases parameters id with ⟨rfl,(rfl|rfl|rfl)⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,Or.inl ⟨rfl,(at_three ok prime).mp id⟩⟩
    · exact Or.inl ⟨rfl,Or.inr (Or.inl ⟨rfl,(at_five ok prime).mp id⟩)⟩
    · exact Or.inl ⟨rfl,Or.inr (Or.inr ⟨rfl,(at_seven ok prime).mp id⟩)⟩
    · exact Or.inr ⟨rfl,rfl,(from_seven ok prime).mp id⟩
  · rintro (⟨rfl,(⟨rfl,w⟩ | ⟨rfl,w⟩ | ⟨rfl,w⟩)⟩ | ⟨rfl,rfl,w⟩)
    · exact (at_three ok prime).mpr w
    · exact (at_five ok prime).mpr w
    · exact (at_seven ok prime).mpr w
    · exact (from_seven ok prime).mpr w

end PrimePathWordClassification
