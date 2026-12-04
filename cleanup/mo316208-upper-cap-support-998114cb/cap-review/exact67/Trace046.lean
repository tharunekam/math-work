import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q046 : List Edge := [(38,83), (56,65), (58,63), (62,59)]

private theorem n46_3 : ExactCoverTrace.Refutation (required q046) hits (options q046) [⟨.K, 38, -3⟩, ⟨.K, 38, 3⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q046 [⟨.K, 38, -3⟩, ⟨.K, 38, 3⟩, ⟨.T, 30, -5⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n46_2 : ExactCoverTrace.Refutation (required q046) hits (options q046) [⟨.K, 38, 3⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q046 [⟨.K, 38, 3⟩, ⟨.T, 30, -5⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n46_3

private theorem n46_1 : ExactCoverTrace.Refutation (required q046) hits (options q046) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q046 [⟨.T, 30, -5⟩] (⟨false, 2⟩ : Slot) = [⟨.K, 38, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n46_2

private theorem n46_0 : ExactCoverTrace.Refutation (required q046) hits (options q046) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q046 [] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n46_1

theorem exclude046 (chosen : Tile → Prop) : ¬ DegreeCover q046 chosen :=
  noCoverOfTrace n46_0 chosen
end ExactTileC90All
