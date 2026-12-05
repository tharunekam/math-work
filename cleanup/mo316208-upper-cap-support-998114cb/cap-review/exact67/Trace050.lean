import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q050 : List Edge := [(42,51), (54,39), (64,29), (78,15)]

private theorem n50_1 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.G, 32, -5⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n50_5 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.G, 51, -8⟩, ⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n50_4 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n50_5

private theorem n50_7 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 18⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.G, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 18⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n50_9 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.T, 70, 2⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 66⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.T, 70, 2⟩, ⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 66⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n50_8 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 82⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.T, 51, -8⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 82⟩ : Slot) = [⟨.T, 70, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n50_9

private theorem n50_6 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 3⟩ : Slot) = [⟨.T, 51, -8⟩, ⟨.G, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n50_8
  · exact n50_7

private theorem n50_3 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n50_6
  · exact n50_4

private theorem n50_11 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.K, 25, 2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.K, 25, 2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n50_10 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n50_11

private theorem n50_2 : ExactCoverTrace.Refutation (required q050) hits (options q050) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩, ⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n50_10
  · exact n50_3

private theorem n50_0 : ExactCoverTrace.Refutation (required q050) hits (options q050) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q050 [] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n50_1
  · exact n50_2

theorem exclude050 (chosen : Tile → Prop) : ¬ DegreeCover q050 chosen :=
  noCoverOfTrace n50_0 chosen
end ExactTileC90All
