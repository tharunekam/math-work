import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q043 : List Edge := [(38,41), (42,37), (44,35), (62,17)]

private theorem n43_1 : ExactCoverTrace.Refutation (required q043) hits (options q043) [⟨.K, 41, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q043 [⟨.K, 41, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n43_2 : ExactCoverTrace.Refutation (required q043) hits (options q043) [⟨.T, 41, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q043 [⟨.T, 41, -6⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n43_0 : ExactCoverTrace.Refutation (required q043) hits (options q043) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q043 [] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n43_2
  · exact n43_1

theorem exclude043 (chosen : Tile → Prop) : ¬ DegreeCover q043 chosen :=
  noCoverOfTrace n43_0 chosen
end ExactTileC90All
