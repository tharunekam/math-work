import E19PrunedSevenCoverage
import E19FilteredPalette6
import E19FilteredPalette7
import E19PrunedH3Assembly

namespace E19PrunedLowRanks
open E19PrunedH3Assembly E19SurvivorSafety E19CensusInduction E19PaletteTransport

theorem six : ExactAt 6 := by
  intro rows legal nd size
  obtain ⟨p,hp,iso⟩ := E19CensusFirst6.covers legal nd (Nat.le_of_eq size)
  rw [size] at hp
  change p ∈ E19IndexedRank6.bank.rows at hp
  exact classify_from_catalog E19FilteredPalette6.covers ⟨p,hp,iso⟩

theorem seven : ExactAt 7 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons m tail =>
    have lower : tail.length = 6 := by
      simp only [List.length_cons] at size
      omega
    exact E19SurvivorSafety.classify (E19PrunedSevenCoverage.covers legal nd lower)
      legal E19FilteredPalette7.covers

end E19PrunedLowRanks
#print axioms E19PrunedLowRanks.six
#print axioms E19PrunedLowRanks.seven
