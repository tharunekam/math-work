module
prelude
public import W868Draft.NineMaskSemantics

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.SignedPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,2,7),(0,2,8),(0,6,7),(1,2,7),(1,2,8),(1,5,8),(3,4,5),(3,4,6),(3,5,8),(4,6,7)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 12799764998 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper187920 : Proper 12799764998 187920 := by decide
private theorem proper242832 : Proper 12799764998 242832 := by decide
private theorem proper256080 : Proper 12799764998 256080 := by decide
private theorem proper256272 : Proper 12799764998 256272 := by decide

private theorem node1 : Task 12799764998 triangles [] 9 0 := by
  apply zero_count 256272
  refine ⟨proper256272,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 12799764998 triangles [] 9 1 := by
  refine weighted_leaf [(256272,1),(256080,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 9 →
        (charge blocks s [(256272,1),(256080,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node3 : Task 12799764998 triangles [] 9 2 := by
  refine weighted_leaf [(256272,1),(187920,1),(256080,1),(242832,1)] ?_ 1 (-3) (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    ·
      refine ⟨proper256272,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper187920,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper256080,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242832,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(2-1) ≤ 9 →
        (charge blocks s [(256272,1),(187920,1),(256080,1),(242832,1)] : Int) ≤ 1 * (cost s : Int) + (-3) := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

theorem checked : Result 12799764998 (28-edgeCount 12799764998) := by
  have count : edgeCount 12799764998 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.SignedPilot

#print axioms W868.NineMasks.SignedPilot.checked
