import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q065 : List Edge := [(60,63), (64,59), (66,57), (84,39)]

private theorem n65_4 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.T, 36, -5⟩, ⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.T, 36, -5⟩, ⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n65_3 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_4

private theorem n65_2 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_3

private theorem n65_8 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 35, 2⟩, ⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 25⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 35, 2⟩, ⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 25⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n65_7 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 38, -3⟩, ⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨false, 11⟩ : Slot) = [⟨.K, 35, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_8

private theorem n65_6 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 25, -2⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_7

private theorem n65_11 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 39, -3⟩, ⟨.H, 78, -1⟩, ⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 12⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 39, -3⟩, ⟨.H, 78, -1⟩, ⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨false, 12⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n65_10 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.H, 78, -1⟩, ⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.H, 78, -1⟩, ⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 39, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_11

private theorem n65_9 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 84⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 37, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨false, 84⟩ : Slot) = [⟨.H, 78, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_10

private theorem n65_5 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n65_9
  · exact n65_6

private theorem n65_1 : ExactCoverTrace.Refutation (required q065) hits (options q065) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [⟨.K, 25, 2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n65_5
  · exact n65_2

private theorem n65_0 : ExactCoverTrace.Refutation (required q065) hits (options q065) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q065 [] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n65_1

theorem exclude065 (chosen : Tile → Prop) : ¬ DegreeCover q065 chosen :=
  noCoverOfTrace n65_0 chosen
end ExactTileC90All
