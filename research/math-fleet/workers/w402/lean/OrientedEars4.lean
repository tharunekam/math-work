import ReverseEars

namespace W402.OrientedEars4

open SimpleGraph

private theorem shape0 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 4)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 ≠ e.ear 2)
    (h2 : e.ear 2 ≠ e.ear 3)
    (h3 : e.ear 3 ≠ e.ear 4) : EarSeed G a b 4 0 := by
  have neq0_1 : e.path 0 ≠ e.path 4 := fun eq => (by decide : 0 ≠ 4) (e.distinct 0 (by decide) 4 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : e.path 0 ≠ e.ear 4 := (e.separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 4 ≠ e.path 1 := fun eq => (by decide : 4 ≠ 1) (e.distinct 4 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 4 ≠ e.path 2 := fun eq => (by decide : 4 ≠ 2) (e.distinct 4 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 4 ≠ e.path 3 := fun eq => (by decide : 4 ≠ 3) (e.distinct 4 (by decide) 3 (by decide) eq)
  have neq1_5 : e.path 4 ≠ e.ear 0 := (e.separate 0 (by decide) 4 (by decide)).symm
  have neq1_6 : e.path 4 ≠ e.ear 1 := (e.separate 1 (by decide) 4 (by decide)).symm
  have neq1_7 : e.path 4 ≠ e.ear 2 := (e.separate 2 (by decide) 4 (by decide)).symm
  have neq1_8 : e.path 4 ≠ e.ear 3 := (e.separate 3 (by decide) 4 (by decide)).symm
  have neq1_9 : e.path 4 ≠ e.ear 4 := (e.separate 4 (by decide) 4 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.path 3 := fun eq => (by decide : 1 ≠ 3) (e.distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : e.path 1 ≠ e.ear 4 := (e.separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.path 3 := fun eq => (by decide : 2 ≠ 3) (e.distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : e.path 2 ≠ e.ear 4 := (e.separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq4_6 : e.path 3 ≠ e.ear 1 := (e.separate 1 (by decide) 3 (by decide)).symm
  have neq4_7 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : e.path 3 ≠ e.ear 4 := (e.separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : e.ear 0 ≠ e.ear 1 := h0
  have neq5_7 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq5_8 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_9 : e.ear 0 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_7 : e.ear 1 ≠ e.ear 2 := h1
  have neq6_8 : e.ear 1 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : e.ear 1 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 1 (by decide) 4 (by decide) eq).2
    omega
  have neq7_8 : e.ear 2 ≠ e.ear 3 := h2
  have neq7_9 : e.ear 2 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq8_9 : e.ear 3 ≠ e.ear 4 := h3
  refine ⟨[e.path 0, e.path 4, e.path 1, e.path 2, e.path 3, e.ear 0, e.ear 1, e.ear 2, e.ear 3, e.ear 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq5_6,neq5_7,neq5_8,neq5_9,neq6_7,neq6_8,neq6_9,neq7_8,neq7_9,neq8_9]
  · change [e.path 0,e.path 4] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,1),(0,5),(2,6),(3,7),(4,8),(1,9)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 4 (by decide)⟩

private theorem shape1 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 4)
    (h0 : e.ear 0 = e.ear 1)
    (h2 : e.ear 2 ≠ e.ear 3)
    (h3 : e.ear 3 ≠ e.ear 4) : EarSeed G a b 4 1 := by
  have neq0_1 : e.path 0 ≠ e.path 4 := fun eq => (by decide : 0 ≠ 4) (e.distinct 0 (by decide) 4 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq0_8 : e.path 0 ≠ e.ear 4 := (e.separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 4 ≠ e.path 1 := fun eq => (by decide : 4 ≠ 1) (e.distinct 4 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 4 ≠ e.path 2 := fun eq => (by decide : 4 ≠ 2) (e.distinct 4 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 4 ≠ e.path 3 := fun eq => (by decide : 4 ≠ 3) (e.distinct 4 (by decide) 3 (by decide) eq)
  have neq1_5 : e.path 4 ≠ e.ear 0 := (e.separate 0 (by decide) 4 (by decide)).symm
  have neq1_6 : e.path 4 ≠ e.ear 2 := (e.separate 2 (by decide) 4 (by decide)).symm
  have neq1_7 : e.path 4 ≠ e.ear 3 := (e.separate 3 (by decide) 4 (by decide)).symm
  have neq1_8 : e.path 4 ≠ e.ear 4 := (e.separate 4 (by decide) 4 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.path 3 := fun eq => (by decide : 1 ≠ 3) (e.distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq2_8 : e.path 1 ≠ e.ear 4 := (e.separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.path 3 := fun eq => (by decide : 2 ≠ 3) (e.distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq3_8 : e.path 2 ≠ e.ear 4 := (e.separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq4_6 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq4_7 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq4_8 : e.path 3 ≠ e.ear 4 := (e.separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq5_7 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_8 : e.ear 0 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_7 : e.ear 2 ≠ e.ear 3 := h2
  have neq6_8 : e.ear 2 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq7_8 : e.ear 3 ≠ e.ear 4 := h3
  refine ⟨[e.path 0, e.path 4, e.path 1, e.path 2, e.path 3, e.ear 0, e.ear 2, e.ear 3, e.ear 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq4_5,neq4_6,neq4_7,neq4_8,neq5_6,neq5_7,neq5_8,neq6_7,neq6_8,neq7_8]
  · change [e.path 0,e.path 4] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,1),(0,5),(2,5),(3,6),(4,7),(1,8)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 4 (by decide)⟩

private theorem shape2 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 4)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 = e.ear 2)
    (h3 : e.ear 3 ≠ e.ear 4) : EarSeed G a b 4 2 := by
  have neq0_1 : e.path 0 ≠ e.path 4 := fun eq => (by decide : 0 ≠ 4) (e.distinct 0 (by decide) 4 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq0_8 : e.path 0 ≠ e.ear 4 := (e.separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 4 ≠ e.path 1 := fun eq => (by decide : 4 ≠ 1) (e.distinct 4 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 4 ≠ e.path 2 := fun eq => (by decide : 4 ≠ 2) (e.distinct 4 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 4 ≠ e.path 3 := fun eq => (by decide : 4 ≠ 3) (e.distinct 4 (by decide) 3 (by decide) eq)
  have neq1_5 : e.path 4 ≠ e.ear 0 := (e.separate 0 (by decide) 4 (by decide)).symm
  have neq1_6 : e.path 4 ≠ e.ear 1 := (e.separate 1 (by decide) 4 (by decide)).symm
  have neq1_7 : e.path 4 ≠ e.ear 3 := (e.separate 3 (by decide) 4 (by decide)).symm
  have neq1_8 : e.path 4 ≠ e.ear 4 := (e.separate 4 (by decide) 4 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.path 3 := fun eq => (by decide : 1 ≠ 3) (e.distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq2_8 : e.path 1 ≠ e.ear 4 := (e.separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.path 3 := fun eq => (by decide : 2 ≠ 3) (e.distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq3_8 : e.path 2 ≠ e.ear 4 := (e.separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq4_6 : e.path 3 ≠ e.ear 1 := (e.separate 1 (by decide) 3 (by decide)).symm
  have neq4_7 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq4_8 : e.path 3 ≠ e.ear 4 := (e.separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : e.ear 0 ≠ e.ear 1 := h0
  have neq5_7 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_8 : e.ear 0 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_7 : e.ear 1 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq6_8 : e.ear 1 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 1 (by decide) 4 (by decide) eq).2
    omega
  have neq7_8 : e.ear 3 ≠ e.ear 4 := h3
  refine ⟨[e.path 0, e.path 4, e.path 1, e.path 2, e.path 3, e.ear 0, e.ear 1, e.ear 3, e.ear 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq4_5,neq4_6,neq4_7,neq4_8,neq5_6,neq5_7,neq5_8,neq6_7,neq6_8,neq7_8]
  · change [e.path 0,e.path 4] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,1),(0,5),(2,6),(3,6),(4,7),(1,8)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h1]; exact e.attached 2 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 4 (by decide)⟩

private theorem shape5 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 4)
    (h0 : e.ear 0 = e.ear 1)
    (h2 : e.ear 2 = e.ear 3) : EarSeed G a b 4 5 := by
  have neq0_1 : e.path 0 ≠ e.path 4 := fun eq => (by decide : 0 ≠ 4) (e.distinct 0 (by decide) 4 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 4 := (e.separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 4 ≠ e.path 1 := fun eq => (by decide : 4 ≠ 1) (e.distinct 4 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 4 ≠ e.path 2 := fun eq => (by decide : 4 ≠ 2) (e.distinct 4 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 4 ≠ e.path 3 := fun eq => (by decide : 4 ≠ 3) (e.distinct 4 (by decide) 3 (by decide) eq)
  have neq1_5 : e.path 4 ≠ e.ear 0 := (e.separate 0 (by decide) 4 (by decide)).symm
  have neq1_6 : e.path 4 ≠ e.ear 2 := (e.separate 2 (by decide) 4 (by decide)).symm
  have neq1_7 : e.path 4 ≠ e.ear 4 := (e.separate 4 (by decide) 4 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.path 3 := fun eq => (by decide : 1 ≠ 3) (e.distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 4 := (e.separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.path 3 := fun eq => (by decide : 2 ≠ 3) (e.distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 4 := (e.separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq4_6 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq4_7 : e.path 3 ≠ e.ear 4 := (e.separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq5_7 : e.ear 0 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_7 : e.ear 2 ≠ e.ear 4 := by
    intro eq
    have bound := (e.close 2 (by decide) 4 (by decide) eq).2
    omega
  refine ⟨[e.path 0, e.path 4, e.path 1, e.path 2, e.path 3, e.ear 0, e.ear 2, e.ear 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq3_4,neq3_5,neq3_6,neq3_7,neq4_5,neq4_6,neq4_7,neq5_6,neq5_7,neq6_7]
  · change [e.path 0,e.path 4] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,1),(0,5),(2,5),(3,6),(4,6),(1,7)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h2]; exact e.attached 3 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 4 (by decide)⟩

private theorem shape9 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 4)
    (h0 : e.ear 0 = e.ear 1)
    (h2 : e.ear 2 ≠ e.ear 3)
    (h3 : e.ear 3 = e.ear 4) : EarSeed G a b 4 9 := by
  have neq0_1 : e.path 0 ≠ e.path 4 := fun eq => (by decide : 0 ≠ 4) (e.distinct 0 (by decide) 4 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 4 ≠ e.path 1 := fun eq => (by decide : 4 ≠ 1) (e.distinct 4 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 4 ≠ e.path 2 := fun eq => (by decide : 4 ≠ 2) (e.distinct 4 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 4 ≠ e.path 3 := fun eq => (by decide : 4 ≠ 3) (e.distinct 4 (by decide) 3 (by decide) eq)
  have neq1_5 : e.path 4 ≠ e.ear 0 := (e.separate 0 (by decide) 4 (by decide)).symm
  have neq1_6 : e.path 4 ≠ e.ear 2 := (e.separate 2 (by decide) 4 (by decide)).symm
  have neq1_7 : e.path 4 ≠ e.ear 3 := (e.separate 3 (by decide) 4 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.path 3 := fun eq => (by decide : 1 ≠ 3) (e.distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.path 3 := fun eq => (by decide : 2 ≠ 3) (e.distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq4_5 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq4_6 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq4_7 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq5_6 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq5_7 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_7 : e.ear 2 ≠ e.ear 3 := h2
  refine ⟨[e.path 0, e.path 4, e.path 1, e.path 2, e.path 3, e.ear 0, e.ear 2, e.ear 3],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq3_4,neq3_5,neq3_6,neq3_7,neq4_5,neq4_6,neq4_7,neq5_6,neq5_7,neq6_7]
  · change [e.path 0,e.path 4] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,1),(0,5),(2,5),(3,6),(4,7),(1,7)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 3 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h3]; exact e.attached 4 (by decide))⟩

theorem suffice
    (s0 : SeededDistanceCase 4 0)
    (s1 : SeededDistanceCase 4 1)
    (s2 : SeededDistanceCase 4 2)
    (s5 : SeededDistanceCase 4 5)
    (s9 : SeededDistanceCase 4 9) : ShortDistanceCase 4 := by
  classical
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  obtain ⟨e⟩ := connected_path_ears G (uniqueCommon_of_no_square square) conn 4 distance floor ordinary
  by_cases h0 : e.ear 0 = e.ear 1
  · by_cases h2 : e.ear 2 = e.ear 3
    · exact unoriented_seed s5 V G a b distance cap floor ordinary atA atB near
        (Or.inl (shape5 e h0 h2))
    · by_cases h3 : e.ear 3 = e.ear 4
      · exact unoriented_seed s9 V G a b distance cap floor ordinary atA atB near
          (Or.inl (shape9 e h0 h2 h3))
      · exact unoriented_seed s1 V G a b distance cap floor ordinary atA atB near
          (Or.inl (shape1 e h0 h2 h3))
  · by_cases h1 : e.ear 1 = e.ear 2
    · by_cases h3 : e.ear 3 = e.ear 4
      · exact unoriented_seed s5 V G a b distance cap floor ordinary atA atB near
          (Or.inr (shape5 e.reverse h3.symm h1.symm))
      · exact unoriented_seed s2 V G a b distance cap floor ordinary atA atB near
          (Or.inl (shape2 e h0 h1 h3))
    · by_cases h2 : e.ear 2 = e.ear 3
      · exact unoriented_seed s2 V G a b distance cap floor ordinary atA atB near
          (Or.inr (shape2 e.reverse (fun eq => (e.across_two 2 (by decide)) (h2.trans eq.symm)) h2.symm (Ne.symm h0)))
      · by_cases h3 : e.ear 3 = e.ear 4
        · exact unoriented_seed s1 V G a b distance cap floor ordinary atA atB near
            (Or.inr (shape1 e.reverse h3.symm (Ne.symm h1) (Ne.symm h0)))
        · exact unoriented_seed s0 V G a b distance cap floor ordinary atA atB near
            (Or.inl (shape0 e h0 h1 h2 h3))

end W402.OrientedEars4
