import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q026 : List Edge := [(26,91), (52,65), (66,51), (78,39)]

private theorem n26_1 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 32, -5⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_5 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_4 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_5

private theorem n26_7 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_8 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 82⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 82⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_6 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.T, 51, -8⟩, ⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_8
  · exact n26_7

private theorem n26_3 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_6
  · exact n26_4

private theorem n26_11 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_10 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_11

private theorem n26_14 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_13 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.G, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_14

private theorem n26_12 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 42, -7⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_13

private theorem n26_9 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_12
  · exact n26_10

private theorem n26_2 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩, ⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_9
  · exact n26_3

private theorem n26_17 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 41, -6⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 41, -6⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_16 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 77⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 77⟩ : Slot) = [⟨.T, 41, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_17

private theorem n26_21 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 30, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 30, -4⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_24 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.G, 38, -5⟩, ⟨.T, 26, 4⟩, ⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.G, 38, -5⟩, ⟨.T, 26, 4⟩, ⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n26_23 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 26, 4⟩, ⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 26, 4⟩, ⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 8⟩ : Slot) = [⟨.G, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_24

private theorem n26_22 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 30, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 26, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_23

private theorem n26_20 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 30, -4⟩, ⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_21
  · exact n26_22

private theorem n26_19 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_20

private theorem n26_18 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n26_19

private theorem n26_15 : ExactCoverTrace.Refutation (required q026) hits (options q026) [⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [⟨.T, 32, -5⟩] (⟨false, 1⟩ : Slot) = [⟨.H, 43, 2⟩, ⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n26_16
  · exact n26_18

private theorem n26_0 : ExactCoverTrace.Refutation (required q026) hits (options q026) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q026 [] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩, ⟨.G, 32, -5⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact n26_15
  · exact n26_1
  · exact n26_2

theorem exclude026 (chosen : Tile → Prop) : ¬ DegreeCover q026 chosen :=
  noCoverOfTrace n26_0 chosen
end ExactTileC90All
