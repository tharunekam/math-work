import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q003 : List Edge := [(2,67), (28,41), (42,27), (54,15)]

private theorem n3_3 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_2 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_3

private theorem n3_6 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 55, -6⟩, ⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 55, -6⟩, ⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_5 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] (⟨false, 91⟩ : Slot) = [⟨.T, 55, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_6

private theorem n3_4 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 26, -3⟩, ⟨.H, 42, -2⟩] (⟨true, 92⟩ : Slot) = [⟨.K, 80, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_5

private theorem n3_1 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.H, 42, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 26, -3⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n3_4
  · exact n3_2

private theorem n3_9 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_8 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.K, 32, -2⟩, ⟨.T, 30, -5⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_9

private theorem n3_10 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 38, -5⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 38, -5⟩, ⟨.T, 30, -5⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_7 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 30, -5⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n3_10
  · exact n3_8

private theorem n3_13 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_12 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_13

private theorem n3_16 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.G, 29, 4⟩, ⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 12⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.G, 29, 4⟩, ⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 12⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n3_15 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.K, 80, 1⟩, ⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 5⟩ : Slot) = [⟨.G, 29, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_16

private theorem n3_14 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] (⟨true, 92⟩ : Slot) = [⟨.K, 80, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n3_15

private theorem n3_11 : ExactCoverTrace.Refutation (required q003) hits (options q003) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 26, -3⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n3_14
  · exact n3_12

private theorem n3_0 : ExactCoverTrace.Refutation (required q003) hits (options q003) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q003 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact n3_11
  · exact n3_7
  · exact n3_1

theorem exclude003 (chosen : Tile → Prop) : ¬ DegreeCover q003 chosen :=
  noCoverOfTrace n3_0 chosen
end ExactTileC90All
