import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q051 : List Edge := [(42,63), (48,57), (56,49), (84,21)]

private theorem n51_3 : ExactCoverTrace.Refutation (required q051) hits (options q051) [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q051 [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 30, -5⟩] (⟨true, 92⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n51_2 : ExactCoverTrace.Refutation (required q051) hits (options q051) [⟨.T, 37, -6⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q051 [⟨.T, 37, -6⟩, ⟨.T, 30, -5⟩] (⟨false, 1⟩ : Slot) = [⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n51_3

private theorem n51_1 : ExactCoverTrace.Refutation (required q051) hits (options q051) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q051 [⟨.T, 30, -5⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n51_2

private theorem n51_0 : ExactCoverTrace.Refutation (required q051) hits (options q051) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q051 [] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n51_1

theorem exclude051 (chosen : Tile → Prop) : ¬ DegreeCover q051 chosen :=
  noCoverOfTrace n51_0 chosen
end ExactTileC90All
