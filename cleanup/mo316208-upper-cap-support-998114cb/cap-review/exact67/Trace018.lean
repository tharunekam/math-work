import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q018 : List Edge := [(22,99), (44,77), (50,71), (66,55)]

private theorem n18_3 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.T, 30, -4⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.T, 30, -4⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n18_2 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 30, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n18_3

private theorem n18_1 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.K, 25, -2⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 29, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n18_2

private theorem n18_5 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n18_7 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n18_8 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n18_6 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩, ⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n18_8
  · exact n18_7

private theorem n18_4 : ExactCoverTrace.Refutation (required q018) hits (options q018) [⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [⟨.K, 37, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n18_6
  · exact n18_5

private theorem n18_0 : ExactCoverTrace.Refutation (required q018) hits (options q018) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q018 [] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n18_4
  · exact n18_1

theorem exclude018 (chosen : Tile → Prop) : ¬ DegreeCover q018 chosen :=
  noCoverOfTrace n18_0 chosen
end ExactTileC90All
