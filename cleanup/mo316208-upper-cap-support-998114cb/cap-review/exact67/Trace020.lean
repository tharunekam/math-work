import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q020 : List Edge := [(24,45), (30,39), (38,31), (66,3)]

private theorem n20_2 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.T, 38, -5⟩, ⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.T, 38, -5⟩, ⟨.G, 42, -7⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n20_1 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.G, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.T, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n20_2

private theorem n20_5 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.H, 29, -1⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.H, 29, -1⟩, ⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n20_4 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.K, 25, -2⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.H, 29, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n20_5

private theorem n20_8 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n20_7 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.G, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n20_8

private theorem n20_10 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.T, 32, 5⟩, ⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n20_9 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.T, 43, 7⟩, ⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n20_10

private theorem n20_6 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.T, 37, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩, ⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n20_9
  · exact n20_7

private theorem n20_3 : ExactCoverTrace.Refutation (required q020) hits (options q020) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [⟨.T, 42, -7⟩] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n20_6
  · exact n20_4

private theorem n20_0 : ExactCoverTrace.Refutation (required q020) hits (options q020) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q020 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n20_3
  · exact n20_1

theorem exclude020 (chosen : Tile → Prop) : ¬ DegreeCover q020 chosen :=
  noCoverOfTrace n20_0 chosen
end ExactTileC90All
