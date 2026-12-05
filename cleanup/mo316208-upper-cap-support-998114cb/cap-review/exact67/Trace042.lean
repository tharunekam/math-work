import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q042 : List Edge := [(36,99), (64,71), (72,63), (78,57)]

private theorem n42_4 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.K, 39, -3⟩, ⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.K, 39, -3⟩, ⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 6⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n42_3 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.K, 25, -2⟩, ⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 39, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n42_4

private theorem n42_2 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.H, 42, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n42_3

private theorem n42_7 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.K, 80, 1⟩, ⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.K, 80, 1⟩, ⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨false, 91⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n42_6 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.K, 39, -3⟩, ⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 92⟩ : Slot) = [⟨.K, 80, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n42_7

private theorem n42_5 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.T, 30, -5⟩, ⟨.K, 25, 2⟩] (⟨true, 3⟩ : Slot) = [⟨.K, 39, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n42_6

private theorem n42_1 : ExactCoverTrace.Refutation (required q042) hits (options q042) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [⟨.K, 25, 2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n42_5
  · exact n42_2

private theorem n42_0 : ExactCoverTrace.Refutation (required q042) hits (options q042) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q042 [] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n42_1

theorem exclude042 (chosen : Tile → Prop) : ¬ DegreeCover q042 chosen :=
  noCoverOfTrace n42_0 chosen
end ExactTileC90All
