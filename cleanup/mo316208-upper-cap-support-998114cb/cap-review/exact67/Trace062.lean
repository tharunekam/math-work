import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q062 : List Edge := [(54,57), (58,53), (60,51), (78,33)]

private theorem n62_1 : ExactCoverTrace.Refutation (required q062) hits (options q062) [⟨.T, 41, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q062 [⟨.T, 41, -6⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n62_0 : ExactCoverTrace.Refutation (required q062) hits (options q062) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q062 [] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n62_1

theorem exclude062 (chosen : Tile → Prop) : ¬ DegreeCover q062 chosen :=
  noCoverOfTrace n62_0 chosen
end ExactTileC90All
