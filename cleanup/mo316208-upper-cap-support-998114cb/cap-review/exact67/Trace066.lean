import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q066 : List Edge := [(68,71), (72,67), (74,65), (92,47)]

private theorem n66_3 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_6 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 30, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 30, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_5 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_6

private theorem n66_4 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 42, -7⟩, ⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_5

private theorem n66_2 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 25, 2⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_4
  · exact n66_3

private theorem n66_9 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.G, 42, -7⟩, ⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.G, 42, -7⟩, ⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_10 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 42, -7⟩, ⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 42, -7⟩, ⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_8 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.G, 26, 4⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_10
  · exact n66_9

private theorem n66_13 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 32, -2⟩, ⟨.K, 29, 2⟩, ⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 32, -2⟩, ⟨.K, 29, 2⟩, ⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_12 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 29, 2⟩, ⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 29, 2⟩, ⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_13

private theorem n66_11 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨false, 5⟩ : Slot) = [⟨.K, 29, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_12

private theorem n66_7 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 43, 7⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩, ⟨.G, 26, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_11
  · exact n66_8

private theorem n66_1 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 26, -2⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_7
  · exact n66_2

private theorem n66_17 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 73, 1⟩, ⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 73, 1⟩, ⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨false, 91⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_16 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 85⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 85⟩ : Slot) = [⟨.K, 73, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_17

private theorem n66_20 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 73, 1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 73, 1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨false, 91⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_19 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 85⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 85⟩ : Slot) = [⟨.K, 73, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_20

private theorem n66_18 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_19

private theorem n66_15 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_18
  · exact n66_16

private theorem n66_22 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.G, 61, 3⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 82⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.G, 61, 3⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨true, 82⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_25 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨false, 15⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n66_24 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 30, -5⟩, ⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 75⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 30, -5⟩, ⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨false, 75⟩ : Slot) = [⟨.K, 39, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_25

private theorem n66_23 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 69, -5⟩, ⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n66_24

private theorem n66_21 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.T, 43, 7⟩, ⟨.K, 38, -3⟩] (⟨true, 79⟩ : Slot) = [⟨.T, 69, -5⟩, ⟨.G, 61, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_23
  · exact n66_22

private theorem n66_14 : ExactCoverTrace.Refutation (required q066) hits (options q066) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [⟨.K, 38, -3⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_21
  · exact n66_15

private theorem n66_0 : ExactCoverTrace.Refutation (required q066) hits (options q066) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q066 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n66_14
  · exact n66_1

theorem exclude066 (chosen : Tile → Prop) : ¬ DegreeCover q066 chosen :=
  noCoverOfTrace n66_0 chosen
end ExactTileC90All
