import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q006 : List Edge := [(6,71), (32,45), (46,31), (58,19)]

private theorem n6_5 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n6_4 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.G, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.G, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_5

private theorem n6_7 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 73, 1⟩, ⟨.T, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 99⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 73, 1⟩, ⟨.T, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 99⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n6_6 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 43, 7⟩, ⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 79⟩ : Slot) = [⟨.T, 73, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_7

private theorem n6_3 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n6_6
  · exact n6_4

private theorem n6_11 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 45, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 45, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n6_10 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 15⟩ : Slot) = [⟨.T, 45, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_11

private theorem n6_9 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.G, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_10

private theorem n6_13 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n6_15 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 29, -4⟩, ⟨.K, 38, -3⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 29, -4⟩, ⟨.K, 38, -3⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n6_14 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.K, 38, -3⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.K, 38, -3⟩, ⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 29, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_15

private theorem n6_12 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 43, 7⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩, ⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n6_13
  · exact n6_14

private theorem n6_8 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n6_12
  · exact n6_9

private theorem n6_2 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.K, 79, -1⟩, ⟨.T, 37, -6⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n6_8
  · exact n6_3

private theorem n6_1 : ExactCoverTrace.Refutation (required q006) hits (options q006) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [⟨.T, 37, -6⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_2

private theorem n6_0 : ExactCoverTrace.Refutation (required q006) hits (options q006) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q006 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n6_1

theorem exclude006 (chosen : Tile → Prop) : ¬ DegreeCover q006 chosen :=
  noCoverOfTrace n6_0 chosen
end ExactTileC90All
