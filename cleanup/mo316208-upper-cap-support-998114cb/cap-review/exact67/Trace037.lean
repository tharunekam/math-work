import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q037 : List Edge := [(32,71), (44,59), (58,45), (84,19)]

private theorem n37_2 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 38, -5⟩, ⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 38, -5⟩, ⟨.G, 42, -7⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_1 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_2

private theorem n37_6 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 78⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨true, 78⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_5 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_6

private theorem n37_4 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_5

private theorem n37_9 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_8 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_9

private theorem n37_11 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_10 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_11

private theorem n37_7 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 37, -6⟩, ⟨.H, 42, -2⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n37_10
  · exact n37_8

private theorem n37_3 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.H, 42, -2⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩, ⟨.G, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n37_7
  · exact n37_4

private theorem n37_15 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 35, 4⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 35, 4⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_14 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 11⟩ : Slot) = [⟨.T, 35, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_15

private theorem n37_13 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_14

private theorem n37_18 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.G, 43, 7⟩, ⟨.K, 41, -3⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 77⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.G, 43, 7⟩, ⟨.K, 41, -3⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 77⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_17 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.K, 41, -3⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.K, 41, -3⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 1⟩ : Slot) = [⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_18

private theorem n37_20 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.K, 38, -3⟩, ⟨.T, 29, -4⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.K, 38, -3⟩, ⟨.T, 29, -4⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n37_19 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 29, -4⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 29, -4⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n37_20

private theorem n37_16 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 29, -4⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n37_19
  · exact n37_17

private theorem n37_12 : ExactCoverTrace.Refutation (required q037) hits (options q037) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [⟨.T, 42, -7⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩, ⟨.G, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n37_16
  · exact n37_13

private theorem n37_0 : ExactCoverTrace.Refutation (required q037) hits (options q037) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q037 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact n37_12
  · exact n37_1
  · exact n37_3

theorem exclude037 (chosen : Tile → Prop) : ¬ DegreeCover q037 chosen :=
  noCoverOfTrace n37_0 chosen
end ExactTileC90All
