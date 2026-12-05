import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q031 : List Edge := [(30,39), (42,27), (52,17), (66,3)]

private theorem n31_4 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.T, 38, -5⟩, ⟨.K, 30, -2⟩, ⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.T, 38, -5⟩, ⟨.K, 30, -2⟩, ⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n31_3 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 30, -2⟩, ⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 30, -2⟩, ⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_4

private theorem n31_2 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.G, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_3

private theorem n31_7 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.G, 38, -5⟩, ⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.G, 38, -5⟩, ⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n31_8 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 32, -2⟩, ⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 32, -2⟩, ⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n31_6 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 30, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.G, 38, -5⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n31_7
  · exact n31_8

private theorem n31_5 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_6

private theorem n31_1 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n31_5
  · exact n31_2

private theorem n31_12 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.T, 42, -7⟩, ⟨.K, 29, 2⟩, ⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.T, 42, -7⟩, ⟨.K, 29, 2⟩, ⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n31_11 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 29, 2⟩, ⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 29, 2⟩, ⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_12

private theorem n31_10 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.H, 43, 2⟩, ⟨.K, 38, -3⟩] (⟨false, 5⟩ : Slot) = [⟨.K, 29, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_11

private theorem n31_15 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 32, -2⟩, ⟨.K, 29, 2⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 32, -2⟩, ⟨.K, 29, 2⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n31_14 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 29, 2⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 29, 2⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_15

private theorem n31_13 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨false, 5⟩ : Slot) = [⟨.K, 29, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n31_14

private theorem n31_9 : ExactCoverTrace.Refutation (required q031) hits (options q031) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [⟨.K, 38, -3⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.H, 43, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n31_13
  · exact n31_10

private theorem n31_0 : ExactCoverTrace.Refutation (required q031) hits (options q031) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q031 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n31_9
  · exact n31_1

theorem exclude031 (chosen : Tile → Prop) : ¬ DegreeCover q031 chosen :=
  noCoverOfTrace n31_0 chosen
end ExactTileC90All
