import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q029 : List Edge := [(28,91), (42,77), (52,67), (64,55)]

private theorem n29_3 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.H, 42, -2⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.H, 42, -2⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n29_6 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 32, -2⟩, ⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 32, -2⟩, ⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n29_5 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 38, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_6

private theorem n29_4 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.T, 30, -5⟩, ⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_5

private theorem n29_2 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 29, -2⟩, ⟨.K, 25, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n29_4
  · exact n29_3

private theorem n29_1 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 25, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 25, -2⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 29, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_2

private theorem n29_13 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.G, 32, -5⟩, ⟨.T, 70, 2⟩, ⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.G, 32, -5⟩, ⟨.T, 70, 2⟩, ⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n29_12 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.T, 70, 2⟩, ⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.T, 70, 2⟩, ⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_13

private theorem n29_11 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 76⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 80, 1⟩, ⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 76⟩ : Slot) = [⟨.T, 70, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_12

private theorem n29_10 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.T, 69, -5⟩, ⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 92⟩ : Slot) = [⟨.K, 80, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_11

private theorem n29_9 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 25, 2⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 79⟩ : Slot) = [⟨.T, 69, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_10

private theorem n29_8 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_9

private theorem n29_7 : ExactCoverTrace.Refutation (required q029) hits (options q029) [⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [⟨.K, 37, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n29_8

private theorem n29_0 : ExactCoverTrace.Refutation (required q029) hits (options q029) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q029 [] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n29_7
  · exact n29_1

theorem exclude029 (chosen : Tile → Prop) : ¬ DegreeCover q029 chosen :=
  noCoverOfTrace n29_0 chosen
end ExactTileC90All
