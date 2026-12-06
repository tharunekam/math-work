import ThirteenOrbitRealization
import RegularExceptionalModels

namespace Erdos132.ThirteenRegularRealization

open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.ThirteenOrbitRealization (HasModel)
open Erdos132.RegularExceptionalModels (Realizable)

private theorem of_regular {w : ℕ} (model : Realizable w) : HasModel w := by
  obtain ⟨f,pattern⟩ := model
  exact ⟨f,fun e g => pattern e.val.1 e.val.2 g.val.1 g.val.2 e.property g.property⟩

theorem regular151 : HasModel (representative 151) := by
  rw [Erdos132.ThirteenWordOrbit.lookup151]
  exact of_regular Erdos132.RegularExceptionalModels.model151

theorem regular213 : HasModel (representative 213) := by
  rw [Erdos132.ThirteenWordOrbit.lookup213]
  exact of_regular Erdos132.RegularExceptionalModels.model213

theorem regular214 : HasModel (representative 214) := by
  rw [Erdos132.ThirteenWordOrbit.lookup214]
  exact of_regular Erdos132.RegularExceptionalModels.model214

/-- A realization of every triangular representative, together with the three
regular models, supplies a physical model for every certified word. -/
theorem all_covered
    (triangular : ∀ i : Fin 325, i ≠ 151 → i ≠ 213 → i ≠ 214 → HasModel (representative i))
    {w : ℕ} (covered : Erdos132.ThirteenWordOrbit.Covered w) : HasModel w := by
  apply Erdos132.ThirteenOrbitRealization.of_covered _ covered
  intro i
  by_cases a : i = 151
  · simpa only [a] using regular151
  by_cases b : i = 213
  · simpa only [b] using regular213
  by_cases c : i = 214
  · simpa only [c] using regular214
  exact triangular i a b c

end Erdos132.ThirteenRegularRealization
#print axioms Erdos132.ThirteenRegularRealization.regular151
#print axioms Erdos132.ThirteenRegularRealization.regular213
#print axioms Erdos132.ThirteenRegularRealization.regular214
#print axioms Erdos132.ThirteenRegularRealization.all_covered
