import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q007 : List Edge := [(6,83), (28,61), (34,55), (50,39)]

private theorem n7_4 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 24⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨false, 24⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n7_3 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_4

private theorem n7_7 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.G, 20, 1⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.G, 20, 1⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n7_6 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 14⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨false, 14⟩ : Slot) = [⟨.G, 20, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_7

private theorem n7_5 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_6

private theorem n7_2 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n7_5
  · exact n7_3

private theorem n7_8 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n7_1 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 25, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n7_8
  · exact n7_2

private theorem n7_12 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.G, 32, -5⟩, ⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 18⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.G, 32, -5⟩, ⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 18⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n7_11 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_12

private theorem n7_14 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 55, -3⟩, ⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 55, -3⟩, ⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n7_13 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 55, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_14

private theorem n7_10 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [⟨.H, 29, -1⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n7_11
  · exact n7_13

private theorem n7_9 : ExactCoverTrace.Refutation (required q007) hits (options q007) [⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [⟨.K, 37, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n7_10

private theorem n7_0 : ExactCoverTrace.Refutation (required q007) hits (options q007) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q007 [] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n7_9
  · exact n7_1

theorem exclude007 (chosen : Tile → Prop) : ¬ DegreeCover q007 chosen :=
  noCoverOfTrace n7_0 chosen
end ExactTileC90All
