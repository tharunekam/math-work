import EarSeed

namespace W402.EarCases2

open SimpleGraph

private theorem shape0 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 2)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 ≠ e.ear 2) : EarSeed G a b 2 0 := by
  have neq0_1 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_4 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq0_5 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 2 ≠ e.path 1 := fun eq => (by decide : 2 ≠ 1) (e.distinct 2 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq1_4 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq1_5 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_4 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq2_5 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq3_4 : e.ear 0 ≠ e.ear 1 := h0
  have neq3_5 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq4_5 : e.ear 1 ≠ e.ear 2 := h1
  refine ⟨[e.path 0, e.path 2, e.path 1, e.ear 0, e.ear 1, e.ear 2],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq1_2,neq1_3,neq1_4,neq1_5,neq2_3,neq2_4,neq2_5,neq3_4,neq3_5,neq4_5]
  · change [e.path 0,e.path 2] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,1),(0,3),(2,4),(1,5)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩

private theorem shape2 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 2)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 = e.ear 2) : EarSeed G a b 2 2 := by
  have neq0_1 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_4 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 2 ≠ e.path 1 := fun eq => (by decide : 2 ≠ 1) (e.distinct 2 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq1_4 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_4 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq3_4 : e.ear 0 ≠ e.ear 1 := h0
  refine ⟨[e.path 0, e.path 2, e.path 1, e.ear 0, e.ear 1],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq1_2,neq1_3,neq1_4,neq2_3,neq2_4,neq3_4]
  · change [e.path 0,e.path 2] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,1),(0,3),(2,4),(1,4)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h1]; exact e.attached 2 (by decide))⟩

private theorem shape1 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 2)
    (h0 : e.ear 0 = e.ear 1) : EarSeed G a b 2 1 := by
  have neq0_1 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_4 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 2 ≠ e.path 1 := fun eq => (by decide : 2 ≠ 1) (e.distinct 2 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq1_4 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_4 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq3_4 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  refine ⟨[e.path 0, e.path 2, e.path 1, e.ear 0, e.ear 2],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq1_2,neq1_3,neq1_4,neq2_3,neq2_4,neq3_4]
  · change [e.path 0,e.path 2] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,1),(0,3),(2,3),(1,4)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩

theorem split {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 2)
    (useCase : ∀ mask < 4, (mask &&& (2*mask)) = 0 → EarSeed G a b 2 mask → Dyadic G) : Dyadic G := by
  classical
  by_cases h0 : e.ear 0 = e.ear 1
  · exact useCase 1 (by decide) (by decide) (shape1 e h0)
  · by_cases h1 : e.ear 1 = e.ear 2
    · exact useCase 2 (by decide) (by decide) (shape2 e h0 h1)
    · exact useCase 0 (by decide) (by decide) (shape0 e h0 h1)

end W402.EarCases2
