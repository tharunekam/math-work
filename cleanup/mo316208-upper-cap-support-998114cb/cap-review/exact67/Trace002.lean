import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q002 : List Edge := [(2,65), (30,37), (38,29), (44,23)]

private theorem n2_5 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.K, 41, -3⟩, ⟨.H, 38, -1⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.K, 41, -3⟩, ⟨.H, 38, -1⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n2_4 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.H, 38, -1⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.H, 38, -1⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n2_5

private theorem n2_3 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 17⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨true, 17⟩ : Slot) = [⟨.H, 38, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n2_4

private theorem n2_7 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.K, 38, 3⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.K, 38, 3⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n2_6 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨false, 2⟩ : Slot) = [⟨.K, 38, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n2_7

private theorem n2_2 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.T, 37, -6⟩, ⟨.G, 29, 4⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n2_6
  · exact n2_3

private theorem n2_1 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.G, 29, 4⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.G, 29, 4⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n2_2

private theorem n2_8 : ExactCoverTrace.Refutation (required q002) hits (options q002) [⟨.K, 29, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [⟨.K, 29, 2⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n2_0 : ExactCoverTrace.Refutation (required q002) hits (options q002) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q002 [] (⟨false, 5⟩ : Slot) = [⟨.G, 29, 4⟩, ⟨.K, 29, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n2_1
  · exact n2_8

theorem exclude002 (chosen : Tile → Prop) : ¬ DegreeCover q002 chosen :=
  noCoverOfTrace n2_0 chosen
end ExactTileC90All
