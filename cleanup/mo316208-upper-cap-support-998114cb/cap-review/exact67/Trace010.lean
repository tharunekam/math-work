import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q010 : List Edge := [(8,71), (36,43), (44,35), (50,29)]

private theorem n10_2 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.T, 41, 6⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.T, 41, 6⟩, ⟨.K, 25, 2⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n10_1 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.K, 25, 2⟩] (⟨false, 5⟩ : Slot) = [⟨.T, 41, 6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n10_2

private theorem n10_5 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.K, 29, -2⟩, ⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.K, 29, -2⟩, ⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n10_4 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩] (⟨true, 5⟩ : Slot) = [⟨.K, 29, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n10_5

private theorem n10_7 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.T, 32, 5⟩, ⟨.K, 26, -2⟩, ⟨.T, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.T, 32, 5⟩, ⟨.K, 26, -2⟩, ⟨.T, 43, 7⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n10_6 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.K, 26, -2⟩, ⟨.T, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.K, 26, -2⟩, ⟨.T, 43, 7⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n10_7

private theorem n10_3 : ExactCoverTrace.Refutation (required q010) hits (options q010) [⟨.T, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [⟨.T, 43, 7⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n10_4
  · exact n10_6

private theorem n10_0 : ExactCoverTrace.Refutation (required q010) hits (options q010) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q010 [] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n10_3
  · exact n10_1

theorem exclude010 (chosen : Tile → Prop) : ¬ DegreeCover q010 chosen :=
  noCoverOfTrace n10_0 chosen
end ExactTileC90All
