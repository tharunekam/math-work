import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q027 : List Edge := [(28,37), (40,25), (50,15), (64,1)]

private theorem n27_3 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.G, 37, -6⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.G, 37, -6⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n27_6 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] (⟨true, 15⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n27_5 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 26, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_6

private theorem n27_4 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 25, -2⟩, ⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_5

private theorem n27_2 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.T, 32, 5⟩, ⟨.H, 42, -2⟩] (⟨true, 1⟩ : Slot) = [⟨.G, 37, -6⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n27_3
  · exact n27_4

private theorem n27_1 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.H, 42, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.H, 42, -2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_2

private theorem n27_10 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.T, 32, 5⟩, ⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n27_9 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 32, -2⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_10

private theorem n27_12 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 38, -3⟩, ⟨.T, 26, -3⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 38, -3⟩, ⟨.T, 26, -3⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n27_11 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.T, 26, -3⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.T, 26, -3⟩, ⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_12

private theorem n27_8 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.G, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 26, -3⟩, ⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n27_11
  · exact n27_9

private theorem n27_15 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n27_14 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 32, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 32, -2⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_15

private theorem n27_13 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n27_14

private theorem n27_7 : ExactCoverTrace.Refutation (required q027) hits (options q027) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [⟨.T, 42, -7⟩] (⟨true, 1⟩ : Slot) = [⟨.G, 37, -6⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n27_8
  · exact n27_13

private theorem n27_0 : ExactCoverTrace.Refutation (required q027) hits (options q027) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q027 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n27_7
  · exact n27_1

theorem exclude027 (chosen : Tile → Prop) : ¬ DegreeCover q027 chosen :=
  noCoverOfTrace n27_0 chosen
end ExactTileC90All
