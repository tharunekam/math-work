import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q064 : List Edge := [(58,61), (62,57), (64,55), (82,37)]

private theorem n64_2 : ExactCoverTrace.Refutation (required q064) hits (options q064) [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q064 [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] (⟨false, 91⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n64_3 : ExactCoverTrace.Refutation (required q064) hits (options q064) [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 91⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q064 [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] (⟨false, 91⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n64_1 : ExactCoverTrace.Refutation (required q064) hits (options q064) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q064 [⟨.K, 25, 2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n64_3
  · exact n64_2

private theorem n64_0 : ExactCoverTrace.Refutation (required q064) hits (options q064) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q064 [] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n64_1

theorem exclude064 (chosen : Tile → Prop) : ¬ DegreeCover q064 chosen :=
  noCoverOfTrace n64_0 chosen
end ExactTileC90All
