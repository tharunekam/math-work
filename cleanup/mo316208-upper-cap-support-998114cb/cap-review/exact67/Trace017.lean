import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q017 : List Edge := [(22,67), (40,49), (42,47), (46,43)]

private theorem n17_3 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n17_6 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.T, 27, -4⟩, ⟨.K, 63, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.T, 27, -4⟩, ⟨.K, 63, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n17_5 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.K, 63, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.K, 63, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 3⟩ : Slot) = [⟨.T, 27, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n17_6

private theorem n17_4 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 99⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 99⟩ : Slot) = [⟨.K, 63, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n17_5

private theorem n17_2 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n17_4
  · exact n17_3

private theorem n17_1 : ExactCoverTrace.Refutation (required q017) hits (options q017) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [⟨.T, 37, -6⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n17_2

private theorem n17_0 : ExactCoverTrace.Refutation (required q017) hits (options q017) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q017 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n17_1

theorem exclude017 (chosen : Tile → Prop) : ¬ DegreeCover q017 chosen :=
  noCoverOfTrace n17_0 chosen
end ExactTileC90All
