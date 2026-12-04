import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q019 : List Edge := [(24,27), (28,23), (30,21), (48,3)]

private theorem n19_2 : ExactCoverTrace.Refutation (required q019) hits (options q019) [⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [⟨.H, 29, -1⟩, ⟨.T, 30, -5⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n19_1 : ExactCoverTrace.Refutation (required q019) hits (options q019) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [⟨.T, 30, -5⟩] (⟨true, 8⟩ : Slot) = [⟨.H, 29, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n19_2

private theorem n19_4 : ExactCoverTrace.Refutation (required q019) hits (options q019) [⟨.H, 29, -1⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [⟨.H, 29, -1⟩, ⟨.T, 42, -7⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n19_5 : ExactCoverTrace.Refutation (required q019) hits (options q019) [⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [⟨.T, 26, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n19_3 : ExactCoverTrace.Refutation (required q019) hits (options q019) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 26, -3⟩, ⟨.H, 29, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n19_5
  · exact n19_4

private theorem n19_0 : ExactCoverTrace.Refutation (required q019) hits (options q019) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q019 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n19_3
  · exact n19_1

theorem exclude019 (chosen : Tile → Prop) : ¬ DegreeCover q019 chosen :=
  noCoverOfTrace n19_0 chosen
end ExactTileC90All
