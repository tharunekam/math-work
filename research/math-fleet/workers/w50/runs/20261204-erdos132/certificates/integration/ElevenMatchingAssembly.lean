import ElevenSixAllWords
import ElevenSevenExceptions
import ElevenEightRoots
import ElevenNineRoots
import FieldAtlas5471To5478
import FieldAtlas5479To5486
import FieldAtlas5487To5494
import FieldAtlas5495To5502
import FieldAtlas5503To5506
import ElevenClassifiedWords
import LatticeRareExamples

namespace Erdos132.ElevenMatchingAssembly
open Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances minRareCount)

theorem all_seven (j : Id) (listed : Listed 7 j) :
    GlobalRootExcluded 7 (word 7 j) := by
  have range : 5471≤j.val ∧ j.val≤5506 := by rcases listed with h|h|h|h <;> omega
  have alternative : Residual j ∨ GlobalRootExcluded 7 (word 7 j) := by
    by_cases h₁ : j.val≤5478
    · exact block_5471 j range.1 h₁
    by_cases h₂ : j.val≤5486
    · exact block_5479 j (by omega) h₂
    by_cases h₃ : j.val≤5494
    · exact block_5487 j (by omega) h₃
    by_cases h₄ : j.val≤5502
    · exact block_5495 j (by omega) h₄
    exact block_5503 j (by omega) range.2
  exact alternative.elim (Erdos132.ElevenSevenExceptions.both j listed) id

/-- An alternative to the 165-row field-exclusion atlas: the arity-six
word is arbitrary and the ordinary seven-site atlas supplies just 34 leaves. -/
theorem all_listed (n : ℕ) (j : Id) (listed : Listed n j) :
    GlobalRootExcluded n (word n j) := by
  have arities : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by
    rcases listed with h|h|h|h <;> omega
  rcases arities with rfl|rfl|rfl|rfl
  · exact Erdos132.ElevenSixMaximum.all_words _
  · exact all_seven j listed
  · exact Erdos132.ElevenEightRoots.all_eight j listed
  · exact Erdos132.ElevenNineRoots.all_nine j listed

theorem two_rare (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card :=
  Erdos132.ElevenMaximalRoot.two_rare_of_listed_words all_listed A size

theorem minimum : minRareCount 11=2 := by
  apply le_antisymm Erdos132.LatticeRareExamples.upper_bounds.1
  let values : Set ℕ := {k | ∃ A : Finset Plane, A.card=11 ∧ (rareDistances A).card=k}
  change 2≤sInf values
  have attained : 2∈values :=
    ⟨Erdos132.LatticeRareExamples.physical Erdos132.LatticeRareExamples.eleven,
      Erdos132.LatticeRareExamples.exact_counts.1⟩
  apply le_csInf ⟨2,attained⟩
  rintro k ⟨A,size,rfl⟩
  exact two_rare A size

end Erdos132.ElevenMatchingAssembly
#print axioms Erdos132.ElevenMatchingAssembly.all_seven
#print axioms Erdos132.ElevenMatchingAssembly.all_listed
#print axioms Erdos132.ElevenMatchingAssembly.two_rare
#print axioms Erdos132.ElevenMatchingAssembly.minimum
