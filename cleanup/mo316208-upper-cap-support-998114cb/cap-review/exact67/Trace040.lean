import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q040 : List Edge := [(36,39), (40,35), (42,33), (60,15)]

private theorem n40_5 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.T, 54, 4⟩, ⟨.T, 37, -6⟩, ⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.T, 54, 4⟩, ⟨.T, 37, -6⟩, ⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n40_4 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.T, 37, -6⟩, ⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 78⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.T, 37, -6⟩, ⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨true, 78⟩ : Slot) = [⟨.T, 54, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n40_5

private theorem n40_3 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.G, 36, -5⟩, ⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n40_4

private theorem n40_2 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n40_3

private theorem n40_1 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.H, 42, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n40_2

private theorem n40_7 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.K, 32, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n40_6 : ExactCoverTrace.Refutation (required q040) hits (options q040) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n40_7

private theorem n40_0 : ExactCoverTrace.Refutation (required q040) hits (options q040) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q040 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n40_6
  · exact n40_1

theorem exclude040 (chosen : Tile → Prop) : ¬ DegreeCover q040 chosen :=
  noCoverOfTrace n40_0 chosen
end ExactTileC90All
