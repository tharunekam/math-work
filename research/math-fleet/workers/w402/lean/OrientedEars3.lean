import ReverseEars

namespace W402.OrientedEars3

open SimpleGraph

private theorem shape0 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 3)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 ≠ e.ear 2)
    (h2 : e.ear 2 ≠ e.ear 3) : EarSeed G a b 3 0 := by
  have neq0_1 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_5 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_7 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 3 ≠ e.path 1 := fun eq => (by decide : 3 ≠ 1) (e.distinct 3 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 3 ≠ e.path 2 := fun eq => (by decide : 3 ≠ 2) (e.distinct 3 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq1_5 : e.path 3 ≠ e.ear 1 := (e.separate 1 (by decide) 3 (by decide)).symm
  have neq1_6 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq1_7 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_5 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_7 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_5 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_7 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq4_5 : e.ear 0 ≠ e.ear 1 := h0
  have neq4_6 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq4_7 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_6 : e.ear 1 ≠ e.ear 2 := h1
  have neq5_7 : e.ear 1 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq6_7 : e.ear 2 ≠ e.ear 3 := h2
  refine ⟨[e.path 0, e.path 3, e.path 1, e.path 2, e.ear 0, e.ear 1, e.ear 2, e.ear 3],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq3_4,neq3_5,neq3_6,neq3_7,neq4_5,neq4_6,neq4_7,neq5_6,neq5_7,neq6_7]
  · change [e.path 0,e.path 3] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,1),(0,4),(2,5),(3,6),(1,7)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩

private theorem shape1 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 3)
    (h0 : e.ear 0 = e.ear 1)
    (h2 : e.ear 2 ≠ e.ear 3) : EarSeed G a b 3 1 := by
  have neq0_1 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_5 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 3 ≠ e.path 1 := fun eq => (by decide : 3 ≠ 1) (e.distinct 3 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 3 ≠ e.path 2 := fun eq => (by decide : 3 ≠ 2) (e.distinct 3 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq1_5 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq1_6 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_5 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_5 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq4_5 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq4_6 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_6 : e.ear 2 ≠ e.ear 3 := h2
  refine ⟨[e.path 0, e.path 3, e.path 1, e.path 2, e.ear 0, e.ear 2, e.ear 3],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq2_3,neq2_4,neq2_5,neq2_6,neq3_4,neq3_5,neq3_6,neq4_5,neq4_6,neq5_6]
  · change [e.path 0,e.path 3] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,1),(0,4),(2,4),(3,5),(1,6)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩

private theorem shape2 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 3)
    (h0 : e.ear 0 ≠ e.ear 1)
    (h1 : e.ear 1 = e.ear 2) : EarSeed G a b 3 2 := by
  have neq0_1 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_5 : e.path 0 ≠ e.ear 1 := (e.separate 1 (by decide) 0 (by decide)).symm
  have neq0_6 : e.path 0 ≠ e.ear 3 := (e.separate 3 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 3 ≠ e.path 1 := fun eq => (by decide : 3 ≠ 1) (e.distinct 3 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 3 ≠ e.path 2 := fun eq => (by decide : 3 ≠ 2) (e.distinct 3 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq1_5 : e.path 3 ≠ e.ear 1 := (e.separate 1 (by decide) 3 (by decide)).symm
  have neq1_6 : e.path 3 ≠ e.ear 3 := (e.separate 3 (by decide) 3 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_5 : e.path 1 ≠ e.ear 1 := (e.separate 1 (by decide) 1 (by decide)).symm
  have neq2_6 : e.path 1 ≠ e.ear 3 := (e.separate 3 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_5 : e.path 2 ≠ e.ear 1 := (e.separate 1 (by decide) 2 (by decide)).symm
  have neq3_6 : e.path 2 ≠ e.ear 3 := (e.separate 3 (by decide) 2 (by decide)).symm
  have neq4_5 : e.ear 0 ≠ e.ear 1 := h0
  have neq4_6 : e.ear 0 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq5_6 : e.ear 1 ≠ e.ear 3 := by
    intro eq
    have bound := (e.close 1 (by decide) 3 (by decide) eq).2
    omega
  refine ⟨[e.path 0, e.path 3, e.path 1, e.path 2, e.ear 0, e.ear 1, e.ear 3],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq2_3,neq2_4,neq2_5,neq2_6,neq3_4,neq3_5,neq3_6,neq4_5,neq4_6,neq5_6]
  · change [e.path 0,e.path 3] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,1),(0,4),(2,5),(3,5),(1,6)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h1]; exact e.attached 2 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 3 (by decide)⟩

private theorem shape5 {V : Type*} {G : SimpleGraph V} {a b : V} (e : PathEars G a b 3)
    (h0 : e.ear 0 = e.ear 1)
    (h2 : e.ear 2 = e.ear 3) : EarSeed G a b 3 5 := by
  have neq0_1 : e.path 0 ≠ e.path 3 := fun eq => (by decide : 0 ≠ 3) (e.distinct 0 (by decide) 3 (by decide) eq)
  have neq0_2 : e.path 0 ≠ e.path 1 := fun eq => (by decide : 0 ≠ 1) (e.distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : e.path 0 ≠ e.path 2 := fun eq => (by decide : 0 ≠ 2) (e.distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : e.path 0 ≠ e.ear 0 := (e.separate 0 (by decide) 0 (by decide)).symm
  have neq0_5 : e.path 0 ≠ e.ear 2 := (e.separate 2 (by decide) 0 (by decide)).symm
  have neq1_2 : e.path 3 ≠ e.path 1 := fun eq => (by decide : 3 ≠ 1) (e.distinct 3 (by decide) 1 (by decide) eq)
  have neq1_3 : e.path 3 ≠ e.path 2 := fun eq => (by decide : 3 ≠ 2) (e.distinct 3 (by decide) 2 (by decide) eq)
  have neq1_4 : e.path 3 ≠ e.ear 0 := (e.separate 0 (by decide) 3 (by decide)).symm
  have neq1_5 : e.path 3 ≠ e.ear 2 := (e.separate 2 (by decide) 3 (by decide)).symm
  have neq2_3 : e.path 1 ≠ e.path 2 := fun eq => (by decide : 1 ≠ 2) (e.distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : e.path 1 ≠ e.ear 0 := (e.separate 0 (by decide) 1 (by decide)).symm
  have neq2_5 : e.path 1 ≠ e.ear 2 := (e.separate 2 (by decide) 1 (by decide)).symm
  have neq3_4 : e.path 2 ≠ e.ear 0 := (e.separate 0 (by decide) 2 (by decide)).symm
  have neq3_5 : e.path 2 ≠ e.ear 2 := (e.separate 2 (by decide) 2 (by decide)).symm
  have neq4_5 : e.ear 0 ≠ e.ear 2 := by
    intro eq
    have bound := (e.close 0 (by decide) 2 (by decide) eq).2
    omega
  refine ⟨[e.path 0, e.path 3, e.path 1, e.path 2, e.ear 0, e.ear 2],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq1_2,neq1_3,neq1_4,neq1_5,neq2_3,neq2_4,neq2_5,neq3_4,neq3_5,neq4_5]
  · change [e.path 0,e.path 3] = [a,b]
    rw [e.left,e.right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,1),(0,4),(2,4),(3,5),(1,5)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,e.step 0 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 1 (by decide)⟩
    · exact ⟨by decide,by decide,e.step 2 (by decide)⟩
    · exact ⟨by decide,by decide,e.attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact e.attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,e.attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h2]; exact e.attached 3 (by decide))⟩

theorem suffice
    (s0 : SeededDistanceCase 3 0)
    (s1 : SeededDistanceCase 3 1)
    (s2 : SeededDistanceCase 3 2)
    (s5 : SeededDistanceCase 3 5) : ShortDistanceCase 3 := by
  classical
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  obtain ⟨e⟩ := connected_path_ears G (uniqueCommon_of_no_square square) conn 3 distance floor ordinary
  by_cases h0 : e.ear 0 = e.ear 1
  · by_cases h2 : e.ear 2 = e.ear 3
    · exact unoriented_seed s5 V G a b distance cap floor ordinary atA atB near
        (Or.inl (shape5 e h0 h2))
    · exact unoriented_seed s1 V G a b distance cap floor ordinary atA atB near
        (Or.inl (shape1 e h0 h2))
  · by_cases h1 : e.ear 1 = e.ear 2
    · exact unoriented_seed s2 V G a b distance cap floor ordinary atA atB near
        (Or.inl (shape2 e h0 h1))
    · by_cases h2 : e.ear 2 = e.ear 3
      · exact unoriented_seed s1 V G a b distance cap floor ordinary atA atB near
          (Or.inr (shape1 e.reverse h2.symm (Ne.symm h0)))
      · exact unoriented_seed s0 V G a b distance cap floor ordinary atA atB near
          (Or.inl (shape0 e h0 h1 h2))

end W402.OrientedEars3
