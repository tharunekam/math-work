import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q005 : List Edge := [(6,69), (34,41), (42,33), (48,27)]

private theorem n5_3 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n5_2 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 32, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n5_3

private theorem n5_1 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n5_2

private theorem n5_6 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 29, 2⟩, ⟨.K, 29, -2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 29, 2⟩, ⟨.K, 29, -2⟩, ⟨.K, 38, -3⟩] (⟨true, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n5_5 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 29, -2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 29, -2⟩, ⟨.K, 38, -3⟩] (⟨false, 5⟩ : Slot) = [⟨.K, 29, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n5_6

private theorem n5_7 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 41, -3⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 41, -3⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n5_4 : ExactCoverTrace.Refutation (required q005) hits (options q005) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [⟨.K, 38, -3⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 41, -3⟩, ⟨.K, 29, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n5_7
  · exact n5_5

private theorem n5_0 : ExactCoverTrace.Refutation (required q005) hits (options q005) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q005 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n5_4
  · exact n5_1

theorem exclude005 (chosen : Tile → Prop) : ¬ DegreeCover q005 chosen :=
  noCoverOfTrace n5_0 chosen
end ExactTileC90All
