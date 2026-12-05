import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q021 : List Edge := [(24,63), (36,51), (50,37), (76,11)]

private theorem n21_2 : ExactCoverTrace.Refutation (required q021) hits (options q021) [⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q021 [⟨.G, 24, -3⟩, ⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n21_1 : ExactCoverTrace.Refutation (required q021) hits (options q021) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q021 [⟨.H, 42, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.G, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n21_2

private theorem n21_4 : ExactCoverTrace.Refutation (required q021) hits (options q021) [⟨.T, 32, 5⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q021 [⟨.T, 32, 5⟩, ⟨.T, 30, -5⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n21_3 : ExactCoverTrace.Refutation (required q021) hits (options q021) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q021 [⟨.T, 30, -5⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n21_4

private theorem n21_0 : ExactCoverTrace.Refutation (required q021) hits (options q021) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q021 [] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n21_3
  · exact n21_1

theorem exclude021 (chosen : Tile → Prop) : ¬ DegreeCover q021 chosen :=
  noCoverOfTrace n21_0 chosen
end ExactTileC90All
