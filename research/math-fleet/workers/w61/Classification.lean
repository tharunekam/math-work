import FormalConjectures.ErdosProblems.«592»

open Cardinal Ordinal

namespace Erdos592Research
universe u

/-- The two implications needed for a proposed, explicit ordinal classification.
The red alternative is a copy of the entire order and the blue alternative is a triangle. -/
theorem assemble (answer : Ordinal.{u} → Prop)
    (positive : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → answer β →
      OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3)
    (negative : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ¬ answer β →
      ¬ OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3) :
    Erdos592.erdos_592.answer = answer → type_of% @Erdos592.erdos_592 := by
  intro identification β countable
  rw [identification]
  exact ⟨fun h => Classical.byContradiction (fun hn => negative β countable hn h),
    positive β countable⟩

end Erdos592Research
