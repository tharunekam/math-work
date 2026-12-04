import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q045 : List Edge := [(38,49), (54,33), (60,27), (82,5)]

private theorem n45_3 : ExactCoverTrace.Refutation (required q045) hits (options q045) [⟨.T, 35, 4⟩, ⟨.G, 61, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [⟨.T, 35, 4⟩, ⟨.G, 61, -5⟩, ⟨.T, 37, -6⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n45_2 : ExactCoverTrace.Refutation (required q045) hits (options q045) [⟨.G, 61, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [⟨.G, 61, -5⟩, ⟨.T, 37, -6⟩] (⟨false, 11⟩ : Slot) = [⟨.T, 35, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n45_3

private theorem n45_5 : ExactCoverTrace.Refutation (required q045) hits (options q045) [⟨.T, 35, 4⟩, ⟨.T, 61, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 83⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [⟨.T, 35, 4⟩, ⟨.T, 61, -5⟩, ⟨.T, 37, -6⟩] (⟨false, 83⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n45_4 : ExactCoverTrace.Refutation (required q045) hits (options q045) [⟨.T, 61, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [⟨.T, 61, -5⟩, ⟨.T, 37, -6⟩] (⟨false, 11⟩ : Slot) = [⟨.T, 35, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n45_5

private theorem n45_1 : ExactCoverTrace.Refutation (required q045) hits (options q045) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [⟨.T, 37, -6⟩] (⟨false, 91⟩ : Slot) = [⟨.T, 61, -5⟩, ⟨.G, 61, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n45_4
  · exact n45_2

private theorem n45_0 : ExactCoverTrace.Refutation (required q045) hits (options q045) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q045 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n45_1

theorem exclude045 (chosen : Tile → Prop) : ¬ DegreeCover q045 chosen :=
  noCoverOfTrace n45_0 chosen
end ExactTileC90All
