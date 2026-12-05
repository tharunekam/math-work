import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q055 : List Edge := [(46,91), (64,73), (66,71), (70,67)]

private theorem n55_4 : ExactCoverTrace.Refutation (required q055) hits (options q055) [⟨.T, 43, -3⟩, ⟨.K, 26, -2⟩, ⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q055 [⟨.T, 43, -3⟩, ⟨.K, 26, -2⟩, ⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n55_3 : ExactCoverTrace.Refutation (required q055) hits (options q055) [⟨.K, 26, -2⟩, ⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 25⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q055 [⟨.K, 26, -2⟩, ⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 25⟩ : Slot) = [⟨.T, 43, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n55_4

private theorem n55_2 : ExactCoverTrace.Refutation (required q055) hits (options q055) [⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q055 [⟨.H, 57, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n55_3

private theorem n55_1 : ExactCoverTrace.Refutation (required q055) hits (options q055) [⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 85⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q055 [⟨.K, 25, -2⟩] (⟨true, 85⟩ : Slot) = [⟨.H, 57, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n55_2

private theorem n55_0 : ExactCoverTrace.Refutation (required q055) hits (options q055) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q055 [] (⟨true, 1⟩ : Slot) = [⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n55_1

theorem exclude055 (chosen : Tile → Prop) : ¬ DegreeCover q055 chosen :=
  noCoverOfTrace n55_0 chosen
end ExactTileC90All
