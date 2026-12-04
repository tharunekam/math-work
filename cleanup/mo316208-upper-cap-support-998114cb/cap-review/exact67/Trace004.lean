import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q004 : List Edge := [(6,51), (24,33), (26,31), (30,27)]

private theorem n4_2 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.G, 42, -7⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n4_4 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n4_3 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n4_4

private theorem n4_1 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.K, 37, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.K, 37, -3⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩, ⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n4_3
  · exact n4_2

private theorem n4_7 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 32, -5⟩, ⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n4_6 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 30, -5⟩, ⟨.T, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n4_7

private theorem n4_9 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.H, 57, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.H, 57, -2⟩, ⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n4_8 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 15⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 42, -7⟩, ⟨.T, 37, -6⟩] (⟨true, 15⟩ : Slot) = [⟨.H, 57, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n4_9

private theorem n4_5 : ExactCoverTrace.Refutation (required q004) hits (options q004) [⟨.T, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [⟨.T, 37, -6⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n4_8
  · exact n4_6

private theorem n4_0 : ExactCoverTrace.Refutation (required q004) hits (options q004) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q004 [] (⟨true, 1⟩ : Slot) = [⟨.T, 37, -6⟩, ⟨.K, 37, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n4_5
  · exact n4_1

theorem exclude004 (chosen : Tile → Prop) : ¬ DegreeCover q004 chosen :=
  noCoverOfTrace n4_0 chosen
end ExactTileC90All
