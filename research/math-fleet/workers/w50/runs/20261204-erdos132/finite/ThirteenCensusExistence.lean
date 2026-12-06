import ThirteenRegularRealization
import TriangularRepresentativeIndex
import ThirteenOrbitCoverage

namespace Erdos132.ThirteenCensusExistence

open Erdos132.ThirteenOrbitRealization (HasModel)
open Erdos132.TriangularWordModels (Model Valid)
open Erdos132.WordFrequency (census)

theorem of_valid_models (physical : ∀ m : Model, Valid m → HasModel m.word)
    {w : ℕ} (covered : Erdos132.ThirteenWordOrbit.Covered w) : HasModel w := by
  apply Erdos132.ThirteenRegularRealization.all_covered _ covered
  intro i a b c
  obtain ⟨m,valid,word,_⟩ := Erdos132.TriangularRepresentativeIndex.model i a b c
  exact word ▸ physical m valid

theorem all_10099 (physical : ∀ m : Model, Valid m → HasModel m.word) {w : ℕ}
    (listed : ∃ group ∈ census, ∃ piece ∈ group, w ∈ piece) : HasModel w :=
  of_valid_models physical (Erdos132.ThirteenWordOrbit.complete listed)

end Erdos132.ThirteenCensusExistence
#print axioms Erdos132.ThirteenCensusExistence.of_valid_models
#print axioms Erdos132.ThirteenCensusExistence.all_10099
