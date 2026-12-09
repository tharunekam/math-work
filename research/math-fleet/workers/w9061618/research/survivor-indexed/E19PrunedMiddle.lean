import E19PrunedSevenCoverage
import E19Pruned7To8
import E19Pruned8To9
import E19PrunedTail
import E19FilteredPalette8
import E19FilteredPalette9

namespace E19PrunedMiddle
open E19CensusInduction E19SurvivorSafety E19PrunedH3Assembly E19PrunedTail

theorem seven_alternative (rows : List Nat) (legal : Legal rows) (nd : rows.Nodup)
    (size : rows.length = 7) : Alternative E19SurvivorRank7.bank rows := by
  cases rows with
  | nil => simp at size
  | cons m old =>
    have six : old.length = 6 := by simp only [List.length_cons] at size; omega
    exact E19PrunedSevenCoverage.covers legal nd six

theorem eight_alternative (rows : List Nat) (legal : Legal rows) (nd : rows.Nodup)
    (size : rows.length = 8) : Alternative E19SurvivorRank8.bank rows := by
  cases rows with
  | nil => simp at size
  | cons m old =>
    have seven : old.length = 7 := by simp only [List.length_cons] at size; omega
    have prev : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
    exact E19Pruned7To8.advance_original
      (seven_alternative old prev (List.nodup_cons.mp nd).2 seven) legal nd

theorem nine_alternative : AtNine E19SurvivorRank9.bank := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons m old =>
    have eight : old.length = 8 := by simp only [List.length_cons] at size; omega
    have prev : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
    exact E19Pruned8To9.advance_original
      (eight_alternative old prev (List.nodup_cons.mp nd).2 eight) legal nd

theorem eight : ExactAt 8 :=
  fun rows legal nd size => classify (eight_alternative rows legal nd size) legal E19FilteredPalette8.covers

theorem nine : ExactAt 9 :=
  fun rows legal nd size => classify (nine_alternative rows legal nd size) legal E19FilteredPalette9.covers

end E19PrunedMiddle
#print axioms E19PrunedMiddle.eight_alternative
#print axioms E19PrunedMiddle.nine_alternative
#print axioms E19PrunedMiddle.eight
#print axioms E19PrunedMiddle.nine
