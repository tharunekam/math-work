import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q033 : List Edge := [(30,75), (48,57), (50,55), (54,51)]

private theorem n33_3 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 51, -4⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 51, -4⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 15⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n33_2 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 51, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n33_3

private theorem n33_4 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n33_1 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 25, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n33_4
  · exact n33_2

private theorem n33_6 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n33_9 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.T, 72, 1⟩, ⟨.K, 51, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 76⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.T, 72, 1⟩, ⟨.K, 51, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 76⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n33_8 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 51, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 78⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 51, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 78⟩ : Slot) = [⟨.T, 72, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n33_9

private theorem n33_12 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 32, -2⟩, ⟨.K, 30, -2⟩, ⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 18⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 32, -2⟩, ⟨.K, 30, -2⟩, ⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 18⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n33_11 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 30, -2⟩, ⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 30, -2⟩, ⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n33_12

private theorem n33_10 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.T, 33, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 6⟩ : Slot) = [⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n33_11

private theorem n33_7 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 3⟩ : Slot) = [⟨.T, 33, -5⟩, ⟨.K, 51, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n33_10
  · exact n33_8

private theorem n33_5 : ExactCoverTrace.Refutation (required q033) hits (options q033) [⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [⟨.K, 37, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n33_7
  · exact n33_6

private theorem n33_0 : ExactCoverTrace.Refutation (required q033) hits (options q033) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q033 [] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n33_5
  · exact n33_1

theorem exclude033 (chosen : Tile → Prop) : ¬ DegreeCover q033 chosen :=
  noCoverOfTrace n33_0 chosen
end ExactTileC90All
