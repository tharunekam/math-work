import ElevenAxialPage0
import ElevenAxialPage1
import ElevenAxialPage2
import ElevenAxialPage3
import ElevenAxialPage4
import ElevenAxialPage5
import ElevenCappedCatalogue

namespace Erdos132.ElevenAxialCharts
open Erdos132.ElevenCappedCatalogue (words regularWord)

/-- Each of the 31 deletion words is the regular word or forces a triangular frame. -/
theorem word_types {w : Nat} (listed : w∈words) (r : Realization w) : w=regularWord ∨ Framed r := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (chart00 r)
  · exact Or.inr (chart01 r)
  · exact Or.inr (chart02 r)
  · exact Or.inr (chart03 r)
  · exact Or.inr (chart04 r)
  · exact Or.inr (chart05 r)
  · exact Or.inr (chart06 r)
  · exact Or.inr (chart07 r)
  · exact Or.inr (chart08 r)
  · exact Or.inr (chart09 r)
  · exact Or.inr (chart10 r)
  · exact Or.inr (chart11 r)
  · exact Or.inr (chart12 r)
  · exact Or.inr (chart13 r)
  · exact Or.inr (chart14 r)
  · exact Or.inr (chart15 r)
  · exact Or.inr (chart16 r)
  · exact Or.inr (chart17 r)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (chart19 r)
  · exact Or.inr (chart20 r)
  · exact Or.inr (chart21 r)
  · exact Or.inr (chart22 r)
  · exact Or.inr (chart23 r)
  · exact Or.inr (chart24 r)
  · exact Or.inr (chart25 r)
  · exact Or.inr (chart26 r)
  · exact Or.inr (chart27 r)
  · exact Or.inr (chart28 r)
  · exact Or.inr (chart29 r)
  · exact Or.inr (chart30 r)

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.word_types
