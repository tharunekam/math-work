module
prelude
public import W868Draft.NineMaskSemantics

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.ConstantPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,5,6),(0,5,7),(0,5,8),(1,4,6),(1,4,7),(1,4,8),(1,5,6),(1,5,7),(1,5,8),(2,3,6),(2,3,7),(2,3,8),(2,5,6),(2,5,7),(2,5,8),(3,4,6),(3,4,7),(3,4,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 17045626528 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper259648 : Proper 17045626528 259648 := by decide

private theorem node1 : Task 17045626528 triangles [] 4 0 := by
  apply zero_count 259648
  refine ⟨proper259648,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 17045626528 triangles [] 4 1 := by
  refine constant_leaf 259648 ?_ ?_
  ·
    refine ⟨proper259648,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 → blocks s 259648 = false := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

theorem checked : Result 17045626528 (28-edgeCount 17045626528) := by
  have count : edgeCount 17045626528 = 24 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | k+2 => omega

end W868.NineMasks.ConstantPilot

#print axioms W868.NineMasks.ConstantPilot.checked
