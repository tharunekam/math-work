import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q036 : List Edge := [(32,53), (38,47), (46,39), (74,11)]

private theorem n36_1 : ExactCoverTrace.Refutation (required q036) hits (options q036) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q036 [⟨.K, 38, -3⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n36_0 : ExactCoverTrace.Refutation (required q036) hits (options q036) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q036 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n36_1

theorem exclude036 (chosen : Tile → Prop) : ¬ DegreeCover q036 chosen :=
  noCoverOfTrace n36_0 chosen
end ExactTileC90All
