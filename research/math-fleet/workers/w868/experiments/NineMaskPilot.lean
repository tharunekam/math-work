module
prelude
public import W868Draft.NineMaskSemantics

@[expose] public section
namespace W868.NineMasks.Pilot

open W868.NineMasks W868.CoverSearch W868.PositiveCover

private def triangles : List Triple := [(0,5,6), (0,5,7), (1,2,6), (1,2,7), (1,2,8), (1,4,6), (1,4,8), (2,3,7), (2,3,8), (3,4,5), (3,4,8), (3,5,7), (4,5,6)]

private theorem triangles_valid : ∀ t ∈ triangles, Triangle 8421893796 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper0 : Proper 8421893796 194832 := by decide
private theorem proper1 : Proper 8421893796 243216 := by decide
private theorem proper2 : Proper 8421893796 255108 := by decide

private theorem initial : Task 8421893796 triangles [] 6 0 :=
  zero_count 194832 ⟨proper0,fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem weighted : Task 8421893796 triangles [] 6 1 := by
  refine weighted_leaf [(243216,1),(255108,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨proper1,fun _ h => False.elim (List.not_mem_nil h)⟩
    · exact ⟨proper2,fun _ h => False.elim (List.not_mem_nil h)⟩
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 6 →
        (charge blocks s [(243216,1),(255108,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

theorem checked : Result 8421893796 (28-edgeCount 8421893796) := by
  have count : edgeCount 8421893796 = 22 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact initial
  | 1 => exact weighted
  | k+2 => omega

end W868.NineMasks.Pilot

#print axioms W868.NineMasks.Pilot.checked
