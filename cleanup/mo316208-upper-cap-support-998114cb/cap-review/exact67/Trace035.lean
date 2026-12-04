import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q035 : List Edge := [(32,41), (44,29), (54,19), (68,5)]

private theorem n35_3 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 43, 7⟩, ⟨.G, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 43, 7⟩, ⟨.G, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n35_2 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.G, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.G, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_3

private theorem n35_6 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.H, 43, 2⟩, ⟨.H, 42, -2⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.H, 43, 2⟩, ⟨.H, 42, -2⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n35_5 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.H, 42, -2⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.H, 42, -2⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨true, 15⟩ : Slot) = [⟨.H, 43, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_6

private theorem n35_9 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 51, -4⟩, ⟨.T, 35, 4⟩, ⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 71⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 51, -4⟩, ⟨.T, 35, 4⟩, ⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨false, 71⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n35_8 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 35, 4⟩, ⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 35, 4⟩, ⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 51, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_9

private theorem n35_7 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 30, -5⟩, ⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨false, 11⟩ : Slot) = [⟨.T, 35, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_8

private theorem n35_4 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n35_7
  · exact n35_5

private theorem n35_1 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.G, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.G, 32, -5⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 36, -5⟩, ⟨.G, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n35_4
  · exact n35_2

private theorem n35_13 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.H, 42, -2⟩, ⟨.K, 29, -2⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.H, 42, -2⟩, ⟨.K, 29, -2⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n35_12 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 29, -2⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 29, -2⟩, ⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 0⟩ : Slot) = [⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_13

private theorem n35_11 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.H, 43, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 29, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_12

private theorem n35_18 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 62, 1⟩, ⟨.K, 79, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 74⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 62, 1⟩, ⟨.K, 79, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 74⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n35_17 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 79, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 74⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 79, -1⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 74⟩ : Slot) = [⟨.K, 62, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_18

private theorem n35_16 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_17

private theorem n35_15 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_16

private theorem n35_14 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.K, 25, 2⟩, ⟨.T, 32, -5⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n35_15

private theorem n35_10 : ExactCoverTrace.Refutation (required q035) hits (options q035) [⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [⟨.T, 32, -5⟩] (⟨false, 1⟩ : Slot) = [⟨.H, 43, 2⟩, ⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n35_11
  · exact n35_14

private theorem n35_0 : ExactCoverTrace.Refutation (required q035) hits (options q035) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q035 [] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩, ⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n35_10
  · exact n35_1

theorem exclude035 (chosen : Tile → Prop) : ¬ DegreeCover q035 chosen :=
  noCoverOfTrace n35_0 chosen
end ExactTileC90All
