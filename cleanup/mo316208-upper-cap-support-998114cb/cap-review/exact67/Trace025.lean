import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q025 : List Edge := [(26,71), (44,53), (46,51), (50,47)]

private theorem n25_2 : ExactCoverTrace.Refutation (required q025) hits (options q025) [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q025 [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n25_1 : ExactCoverTrace.Refutation (required q025) hits (options q025) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q025 [⟨.K, 26, -2⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n25_2

private theorem n25_0 : ExactCoverTrace.Refutation (required q025) hits (options q025) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q025 [] (⟨true, 2⟩ : Slot) = [⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n25_1

theorem exclude025 (chosen : Tile → Prop) : ¬ DegreeCover q025 chosen :=
  noCoverOfTrace n25_0 chosen
end ExactTileC90All
