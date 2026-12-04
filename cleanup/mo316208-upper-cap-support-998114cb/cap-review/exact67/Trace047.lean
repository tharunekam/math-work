import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q047 : List Edge := [(40,43), (44,39), (46,37), (64,19)]

private theorem n47_1 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.G, 37, -6⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n47_5 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.H, 42, -2⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n47_7 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.K, 39, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 79⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.K, 39, -3⟩, ⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] (⟨true, 79⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n47_6 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.T, 42, -7⟩, ⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 39, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n47_7

private theorem n47_4 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.K, 79, -1⟩, ⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n47_6
  · exact n47_5

private theorem n47_3 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.H, 43, 2⟩, ⟨.T, 37, -6⟩] (⟨false, 91⟩ : Slot) = [⟨.K, 79, -1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n47_4

private theorem n47_2 : ExactCoverTrace.Refutation (required q047) hits (options q047) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [⟨.T, 37, -6⟩] (⟨false, 1⟩ : Slot) = [⟨.H, 43, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n47_3

private theorem n47_0 : ExactCoverTrace.Refutation (required q047) hits (options q047) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q047 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩, ⟨.G, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n47_2
  · exact n47_1

theorem exclude047 (chosen : Tile → Prop) : ¬ DegreeCover q047 chosen :=
  noCoverOfTrace n47_0 chosen
end ExactTileC90All
