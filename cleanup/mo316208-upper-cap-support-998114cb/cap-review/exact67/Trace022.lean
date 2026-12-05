import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q022 : List Edge := [(24,69), (42,51), (44,49), (48,45)]

private theorem n22_7 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.H, 46, -1⟩, ⟨.T, 46, -4⟩, ⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 33⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.H, 46, -1⟩, ⟨.T, 46, -4⟩, ⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 33⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n22_6 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 46, -4⟩, ⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 25⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 46, -4⟩, ⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 25⟩ : Slot) = [⟨.H, 46, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_7

private theorem n22_5 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 22⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 26, -3⟩, ⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 22⟩ : Slot) = [⟨.T, 46, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_6

private theorem n22_4 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.K, 38, -3⟩, ⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 26, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_5

private theorem n22_3 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_4

private theorem n22_2 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.H, 42, -2⟩, ⟨.T, 37, -6⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_3

private theorem n22_10 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 61, -1⟩, ⟨.G, 61, -5⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 71⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 61, -1⟩, ⟨.G, 61, -5⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 71⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n22_9 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.G, 61, -5⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 64⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.G, 61, -5⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨false, 64⟩ : Slot) = [⟨.T, 61, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_10

private theorem n22_13 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 49, 5⟩, ⟨.G, 51, -8⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 49, 5⟩, ⟨.G, 51, -8⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n22_12 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.G, 51, -8⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.G, 51, -8⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 79⟩ : Slot) = [⟨.T, 49, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_13

private theorem n22_15 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 49, 5⟩, ⟨.K, 51, -4⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 49, 5⟩, ⟨.K, 51, -4⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n22_14 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.K, 51, -4⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.K, 51, -4⟩, ⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 79⟩ : Slot) = [⟨.T, 49, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_15

private theorem n22_11 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.K, 79, -1⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 3⟩ : Slot) = [⟨.G, 51, -8⟩, ⟨.K, 51, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n22_12
  · exact n22_14

private theorem n22_8 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨false, 91⟩ : Slot) = [⟨.G, 61, -5⟩, ⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n22_9
  · exact n22_11

private theorem n22_1 : ExactCoverTrace.Refutation (required q022) hits (options q022) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [⟨.T, 37, -6⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n22_8
  · exact n22_2

private theorem n22_0 : ExactCoverTrace.Refutation (required q022) hits (options q022) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q022 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n22_1

theorem exclude022 (chosen : Tile → Prop) : ¬ DegreeCover q022 chosen :=
  noCoverOfTrace n22_0 chosen
end ExactTileC90All
