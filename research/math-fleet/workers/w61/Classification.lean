import FormalConjectures.ErdosProblems.«592»

/-! Assembly of the two directions of the ordinal Ramsey classification. -/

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
    ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ answer β) := by
  intro β countable
  exact ⟨fun h => Classical.byContradiction (fun hn => negative β countable hn h),
    positive β countable⟩

-- Elaborate the assembly against the project's registered answer interface.
example (answer : Ordinal.{u} → Prop)
    (positive : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → answer β →
      OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3)
    (negative : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ¬ answer β →
      ¬ OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3) :
    Erdos592.erdos_592.answer = answer → type_of% @Erdos592.erdos_592.{u} := by
  intro identification
  simpa only [identification] using assemble answer positive negative

end Erdos592Research
