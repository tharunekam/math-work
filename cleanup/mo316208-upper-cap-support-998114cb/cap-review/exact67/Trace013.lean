import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q013 : List Edge := [(18,63), (36,45), (38,43), (42,39)]

private theorem n13_3 : ExactCoverTrace.Refutation (required q013) hits (options q013) [⟨.G, 38, -5⟩, ⟨.T, 51, -8⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q013 [⟨.G, 38, -5⟩, ⟨.T, 51, -8⟩, ⟨.H, 42, -2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n13_2 : ExactCoverTrace.Refutation (required q013) hits (options q013) [⟨.T, 51, -8⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q013 [⟨.T, 51, -8⟩, ⟨.H, 42, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.G, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n13_3

private theorem n13_1 : ExactCoverTrace.Refutation (required q013) hits (options q013) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 99⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q013 [⟨.H, 42, -2⟩] (⟨false, 99⟩ : Slot) = [⟨.T, 51, -8⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n13_2

private theorem n13_0 : ExactCoverTrace.Refutation (required q013) hits (options q013) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q013 [] (⟨true, 0⟩ : Slot) = [⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n13_1

theorem exclude013 (chosen : Tile → Prop) : ¬ DegreeCover q013 chosen :=
  noCoverOfTrace n13_0 chosen
end ExactTileC90All
