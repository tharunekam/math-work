import NineSharpReduction
import AmalgamationLevel9

namespace Erdos132.NineSharpReduction

open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
open Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private theorem names :
    ∀k : Fin 4, ∃z : Fin 4, codes (⟨5521+k.val,by omega⟩ : Id)=NineLookup.modelCode z := by
  decide +kernel

/-- The compact physical induction recovers exactly the four nine-site
catalogue rows used by the original Euclidean multiplicity argument. -/
theorem compact_nine : TenDeletionGeometry.NineClassification := by
  intro d actual
  obtain ⟨j,lo,hi,e⟩ := Amalgamation.nine_models d actual
  let k : Fin 4 := ⟨j.val-5521,by omega⟩
  have same : (⟨5521+k.val,by omega⟩ : Id)=j := Fin.ext (by dsimp [k]; omega)
  obtain ⟨z,eq⟩ := names k
  rw [same] at eq
  refine ⟨z,?_⟩
  change Nonempty (Embedding (packed 9 (NineLookup.modelCode z)) d)
  simpa only [←eq] using e

/-- The geometric counterexample reduction with no enumeration assumptions
in its hypotheses. The final spoke exclusions can consume these witnesses. -/
theorem actual_marked_chart (A : Finset Plane) (size : A.card=9) (bad : (rareDistances A).card<3) :
    ∃ (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5),
      Function.Injective L ∧ (∀i,L i∈NineTenReduction.spectrum A) ∧ Realizable d ∧
      (∀i k,i≠k → dist (p i).val (p k).val=L (label d i k)) ∧
      (∀i,pairMultiplicity A (L i)=Fintype.card {t : Fin 9×Fin 9 // t.1≠t.2 ∧ label d t.1 t.2=i}/2) ∧
      (∀i : Fin 5,i.val<3 → 10≤pairMultiplicity A (L i)) ∧
      pairMultiplicity A (L 3)+pairMultiplicity A (L 4)≤6 ∧
      (SevenFrame A p d 4 3 ∨ SevenFrame A p d 3 4 ∨ SixFrame A p L d 4 3) :=
  necessary compact_nine DenseSixRetained.physical Amalgamation.seven_models A size bad

end Erdos132.NineSharpReduction
#print axioms Erdos132.NineSharpReduction.compact_nine
#print axioms Erdos132.NineSharpReduction.actual_marked_chart
