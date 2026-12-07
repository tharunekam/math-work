module
prelude
public import W868Draft.NineMaskPivot

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace W868.NineMasks.PivotPilot
open W868.NineMasks W868.CoverSearch W868.PositiveCover
private def triangles : List Triple := [(0,6,7),(0,7,8),(1,5,8),(1,7,8),(2,7,8),(3,5,6),(4,5,6),(4,5,8),(4,6,7),(4,7,8)]
private theorem triangles_valid : ∀ t ∈ triangles, Triangle 49308035104 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper187524 : Proper 49308035104 187524 := by decide
private theorem proper187540 : Proper 49308035104 187540 := by decide
private theorem proper189456 : Proper 49308035104 189456 := by decide
private theorem proper227392 : Proper 49308035104 227392 := by decide
private theorem proper235536 : Proper 49308035104 235536 := by decide
private theorem proper242052 : Proper 49308035104 242052 := by decide
private theorem proper242068 : Proper 49308035104 242068 := by decide
private theorem proper243776 : Proper 49308035104 243776 := by decide
private theorem proper243780 : Proper 49308035104 243780 := by decide

private theorem node1 : Task 49308035104 triangles [] 9 0 := by
  apply zero_count 227392
  refine ⟨proper227392,?_⟩
  intro s hs
  exact False.elim (List.not_mem_nil hs)

private theorem node2 : Task 49308035104 triangles [] 9 1 := by
  refine weighted_leaf [(187524,1),(242068,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      exact False.elim (List.not_mem_nil hs)
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 9 →
        (charge blocks s [(187524,1),(242068,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node4 : Task 49308035104 triangles [226] 5 1 := by
  refine weighted_leaf [(243780,1),(187524,1),(187540,1)] ?_ 0 2 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    ·
      refine ⟨proper243780,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(243780,1),(187524,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 2 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node5 : Task 49308035104 triangles [228] 5 1 := by
  refine weighted_leaf [(189456,1),(235536,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper235536,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(189456,1),(235536,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node6 : Task 49308035104 triangles [297] 5 1 := by
  refine weighted_leaf [(187524,1),(242068,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242068,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(187524,1),(242068,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node7 : Task 49308035104 triangles [300] 5 1 := by
  refine weighted_leaf [(189456,1),(187540,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper189456,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 5 →
        (charge blocks s [(189456,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node8 : Task 49308035104 triangles [230] 4 1 := by
  refine weighted_leaf [(243776,1),(187540,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper243776,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper187540,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 →
        (charge blocks s [(243776,1),(187540,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node9 : Task 49308035104 triangles [301] 4 1 := by
  refine weighted_leaf [(187524,1),(242052,1)] ?_ 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    ·
      refine ⟨proper187524,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
    ·
      refine ⟨proper242052,?_⟩
      intro s hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl
      decide
  · have rows : ∀ s : Mask, fastLegal triangles s = true → 4 ≤ cost s →
        cost s + 4*(1-1) ≤ 4 →
        (charge blocks s [(187524,1),(242052,1)] : Int) ≤ 0 * (cost s : Int) + 1 := by decide
    intro s floor bound
    exact rows s.val s.property floor bound

private theorem node3 : Task 49308035104 triangles [] 9 2 := by
  refine pivot 227392 ?_ ?_
  ·
    refine ⟨proper227392,?_⟩
    intro s hs
    exact False.elim (List.not_mem_nil hs)
  · intro s hit floor bound
    have choices : ∀ s : Mask, fastLegal triangles s = true →
        blocks s 227392 = true → 4 ≤ cost s → cost s + 4*1 ≤ 9 →
        s.val = 226 ∨ s.val = 228 ∨ s.val = 297 ∨ s.val = 300 ∨ s.val = 230 ∨ s.val = 301 := by decide
    have chosen := choices s.val s.property hit floor bound
    rcases chosen with h | h | h | h | h | h
    · have eq : s.val = (226 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node4
    · have eq : s.val = (228 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node5
    · have eq : s.val = (297 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node6
    · have eq : s.val = (300 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node7
    · have eq : s.val = (230 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node8
    · have eq : s.val = (301 : Mask) := Fin.ext h
      change Task _ _ (s.val :: _) (_ - cost s.val) _
      rw [eq]
      exact node9

theorem checked : Result 49308035104 (28-edgeCount 49308035104) := by
  have count : edgeCount 49308035104 = 19 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact node1
  | 1 => exact node2
  | 2 => exact node3
  | k+3 => omega

end W868.NineMasks.PivotPilot

#print axioms W868.NineMasks.PivotPilot.checked
