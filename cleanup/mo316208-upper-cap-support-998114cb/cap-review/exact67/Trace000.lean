import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q000 : List Edge := [(0,63), (28,35), (36,27), (42,21)]

private theorem n0_3 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n0_2 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n0_3

private theorem n0_4 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.T, 38, -5⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.T, 38, -5⟩, ⟨.K, 26, -2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n0_1 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n0_4
  · exact n0_2

private theorem n0_6 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.K, 32, -2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.K, 32, -2⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n0_7 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.T, 38, -5⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.T, 38, -5⟩, ⟨.K, 38, -3⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n0_5 : ExactCoverTrace.Refutation (required q000) hits (options q000) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [⟨.K, 38, -3⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n0_7
  · exact n0_6

private theorem n0_0 : ExactCoverTrace.Refutation (required q000) hits (options q000) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q000 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n0_5
  · exact n0_1

theorem exclude000 (chosen : Tile → Prop) : ¬ DegreeCover q000 chosen :=
  noCoverOfTrace n0_0 chosen
end ExactTileC90All
