import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q049 : List Edge := [(42,45), (46,41), (48,39), (66,21)]

private theorem n49_1 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.G, 42, -7⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_5 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.K, 25, -2⟩, ⟨.T, 27, 4⟩, ⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 18⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.K, 25, -2⟩, ⟨.T, 27, 4⟩, ⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] (⟨false, 18⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_4 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 27, 4⟩, ⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 27, 4⟩, ⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_5

private theorem n49_3 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.G, 36, -5⟩, ⟨.H, 42, -2⟩] (⟨false, 3⟩ : Slot) = [⟨.T, 27, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_4

private theorem n49_2 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.H, 42, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_3

private theorem n49_10 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.K, 41, -3⟩, ⟨.T, 53, 3⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.K, 41, -3⟩, ⟨.T, 53, 3⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_9 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 53, 3⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 53, 3⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_10

private theorem n49_11 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 65, 2⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 65, 2⟩, ⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_8 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 71⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.K, 79, -1⟩, ⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 71⟩ : Slot) = [⟨.T, 65, 2⟩, ⟨.T, 53, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n49_11
  · exact n49_9

private theorem n49_7 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_8

private theorem n49_13 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.K, 41, -3⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 82⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.K, 41, -3⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 82⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_16 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.G, 72, 1⟩, ⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 82⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.G, 72, 1⟩, ⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 82⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n49_15 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 71⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 71⟩ : Slot) = [⟨.G, 72, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_16

private theorem n49_14 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 41, -6⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n49_15

private theorem n49_12 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n49_14
  · exact n49_13

private theorem n49_6 : ExactCoverTrace.Refutation (required q049) hits (options q049) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [⟨.T, 42, -7⟩] (⟨true, 3⟩ : Slot) = [⟨.T, 51, -8⟩, ⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n49_12
  · exact n49_7

private theorem n49_0 : ExactCoverTrace.Refutation (required q049) hits (options q049) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q049 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact n49_6
  · exact n49_1
  · exact n49_2

theorem exclude049 (chosen : Tile → Prop) : ¬ DegreeCover q049 chosen :=
  noCoverOfTrace n49_0 chosen
end ExactTileC90All
