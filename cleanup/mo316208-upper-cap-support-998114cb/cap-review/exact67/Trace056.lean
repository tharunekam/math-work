import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q056 : List Edge := [(48,51), (52,47), (54,45), (72,27)]

private theorem n56_3 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.G, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_5 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.K, 48, 3⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.K, 48, 3⟩, ⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_4 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 12⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.T, 42, -7⟩, ⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨false, 12⟩ : Slot) = [⟨.K, 48, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n56_5

private theorem n56_2 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.K, 30, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n56_4
  · exact n56_3

private theorem n56_9 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.G, 32, 5⟩, ⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.G, 32, 5⟩, ⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_8 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.T, 42, -7⟩, ⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.G, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n56_9

private theorem n56_7 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.K, 32, -2⟩, ⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n56_8

private theorem n56_6 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n56_7

private theorem n56_1 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.K, 26, -2⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩, ⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n56_6
  · exact n56_2

private theorem n56_11 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.G, 42, -7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.G, 42, -7⟩, ⟨.K, 38, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_12 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.H, 42, -2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.H, 42, -2⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_14 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.H, 32, 1⟩, ⟨.T, 42, -7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.H, 32, 1⟩, ⟨.T, 42, -7⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n56_13 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.T, 42, -7⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.T, 42, -7⟩, ⟨.K, 38, -3⟩] (⟨false, 11⟩ : Slot) = [⟨.H, 32, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n56_14

private theorem n56_10 : ExactCoverTrace.Refutation (required q056) hits (options q056) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [⟨.K, 38, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact n56_13
  · exact n56_11
  · exact n56_12

private theorem n56_0 : ExactCoverTrace.Refutation (required q056) hits (options q056) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q056 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n56_10
  · exact n56_1

theorem exclude056 (chosen : Tile → Prop) : ¬ DegreeCover q056 chosen :=
  noCoverOfTrace n56_0 chosen
end ExactTileC90All
