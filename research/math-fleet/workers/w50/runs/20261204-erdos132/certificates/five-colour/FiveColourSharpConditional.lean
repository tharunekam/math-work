import FiveColourFrequency
import NineClassifiedDistances
import NineTenComplete

namespace Erdos132.FiveColourSharpConditional

open Erdos132.FiveColourCatalogue Erdos132.FiveColourFrequency
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def Covers (n : ℕ) (rows : List Row) : Prop :=
  ∀ A : Finset Plane, A.card = n → (spectrum A).card = 5 →
    ∃ row ∈ rows, ∃ label : Fin 5 → ℝ, Function.Injective label ∧
      (∀ i, label i ∈ spectrum A) ∧
      (∀ i, pairMultiplicity A (label i) = row.count i.val)

private theorem five {n : ℕ} {rows : List Row} (cover : Covers n rows)
    (check : ∀ {row}, row ∈ rows → ThreeLight n row)
    (A : Finset Plane) (size : A.card = n) (small : (spectrum A).card = 5) :
    3 ≤ (rareDistances A).card := by
  obtain ⟨row,selected,label,inj,used,counts⟩ := cover A size small
  exact three_of_histogram label inj used counts (size.symm ▸ check selected)

/-- The unconditional four-colour theorem and the edge budget discharge every
spectrum size except exactly five. Only coverage of the five-colour catalogues
is a premise. -/
theorem nine_and_ten (cover9 : Covers 9 nineRows) (cover10 : Covers 10 tenRows) :
    (∀ A : Finset Plane, A.card = 9 → 3 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 3 ≤ (rareDistances A).card) := by
  constructor
  · intro A size
    by_cases small : (spectrum A).card ≤ 4
    · exact (NineClassifiedDistances.few NineTenComplete.classify A size small).1
    · by_cases mid : (spectrum A).card = 5
      · exact five cover9 nine_light A size mid
      · exact three_of_six A (.inl size) (by omega)
  · intro A size
    have lower : 5 ≤ (spectrum A).card := (NineTenComplete.nine_and_ten.2 A size).1
    by_cases mid : (spectrum A).card = 5
    · exact five cover10 ten_light A size mid
    · exact three_of_six A (.inr size) (by omega)

end Erdos132.FiveColourSharpConditional

#print axioms Erdos132.FiveColourSharpConditional.nine_and_ten
