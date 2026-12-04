import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q060 : List Edge := [(50,71), (56,65), (64,57), (92,29)]

private theorem n60_3 : ExactCoverTrace.Refutation (required q060) hits (options q060) [⟨.G, 20, 3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q060 [⟨.G, 20, 3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n60_2 : ExactCoverTrace.Refutation (required q060) hits (options q060) [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q060 [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨false, 2⟩ : Slot) = [⟨.G, 20, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n60_3

private theorem n60_1 : ExactCoverTrace.Refutation (required q060) hits (options q060) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q060 [⟨.K, 25, 2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n60_2

private theorem n60_0 : ExactCoverTrace.Refutation (required q060) hits (options q060) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q060 [] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n60_1

theorem exclude060 (chosen : Tile → Prop) : ¬ DegreeCover q060 chosen :=
  noCoverOfTrace n60_0 chosen
end ExactTileC90All
