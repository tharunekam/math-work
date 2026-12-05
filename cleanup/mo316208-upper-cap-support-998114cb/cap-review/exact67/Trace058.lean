import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q058 : List Edge := [(48,59), (64,43), (70,37), (92,15)]

private theorem n58_3 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.T, 38, 6⟩, ⟨.K, 25, 2⟩, ⟨.K, 41, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.T, 38, 6⟩, ⟨.K, 25, 2⟩, ⟨.K, 41, -3⟩] (⟨true, 0⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n58_2 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.K, 25, 2⟩, ⟨.K, 41, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.K, 25, 2⟩, ⟨.K, 41, -3⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 38, 6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n58_3

private theorem n58_1 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.K, 41, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.K, 41, -3⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n58_2

private theorem n58_7 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n58_6 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.T, 30, -5⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.T, 30, -5⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n58_7

private theorem n58_9 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.T, 32, 5⟩, ⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.T, 32, 5⟩, ⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n58_8 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n58_9

private theorem n58_5 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.K, 32, -2⟩, ⟨.T, 29, -4⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n58_8
  · exact n58_6

private theorem n58_4 : ExactCoverTrace.Refutation (required q058) hits (options q058) [⟨.T, 29, -4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [⟨.T, 29, -4⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n58_5

private theorem n58_0 : ExactCoverTrace.Refutation (required q058) hits (options q058) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q058 [] (⟨true, 5⟩ : Slot) = [⟨.T, 29, -4⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n58_4
  · exact n58_1

theorem exclude058 (chosen : Tile → Prop) : ¬ DegreeCover q058 chosen :=
  noCoverOfTrace n58_0 chosen
end ExactTileC90All
