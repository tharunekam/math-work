import RequiredLengths
import W402Final

namespace Erdos64.SmallWitness

open SimpleGraph

/-- A uniform choice of dyadic lengths works for every registered graph
if and only if that choice permits lengths four, eight and sixteen. -/
theorem powerCover_iff {four eight sixteen : Prop} :
    PowerCover four eight sixteen ↔ four ∧ eight ∧ sixteen := by
  constructor
  · exact all_three_necessary
  · rintro ⟨h4, h8, h16⟩ W _ G _ M many cap few floor ordinary
    have dyadic := W402.Final.bounded_two_defects W G M many cap few floor ordinary
    rcases dyadic_as_three cap dyadic with c4 | c8 | c16
    · exact Or.inl ⟨h4, c4⟩
    · exact Or.inr (Or.inl ⟨h8, c8⟩)
    · exact Or.inr (Or.inr ⟨h16, c16⟩)

end Erdos64.SmallWitness

#print axioms Erdos64.SmallWitness.powerCover_iff
