import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q016 : List Edge := [(22,43), (28,37), (36,29), (64,1)]

private theorem n16_3 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 32, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n16_2 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_3

private theorem n16_6 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n16_5 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.T, 24, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.T, 24, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_6

private theorem n16_4 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_5

private theorem n16_1 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n16_4
  · exact n16_2

private theorem n16_9 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 32, -2⟩, ⟨.G, 41, -6⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 32, -2⟩, ⟨.G, 41, -6⟩, ⟨.T, 32, -5⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n16_8 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.G, 41, -6⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.G, 41, -6⟩, ⟨.T, 32, -5⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_9

private theorem n16_12 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.T, 38, 6⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.T, 38, 6⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] (⟨true, 0⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n16_11 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 38, 6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_12

private theorem n16_10 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.K, 41, -3⟩, ⟨.T, 32, -5⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n16_11

private theorem n16_7 : ExactCoverTrace.Refutation (required q016) hits (options q016) [⟨.T, 32, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [⟨.T, 32, -5⟩] (⟨true, 5⟩ : Slot) = [⟨.G, 41, -6⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n16_8
  · exact n16_10

private theorem n16_0 : ExactCoverTrace.Refutation (required q016) hits (options q016) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q016 [] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n16_7
  · exact n16_1

theorem exclude016 (chosen : Tile → Prop) : ¬ DegreeCover q016 chosen :=
  noCoverOfTrace n16_0 chosen
end ExactTileC90All
