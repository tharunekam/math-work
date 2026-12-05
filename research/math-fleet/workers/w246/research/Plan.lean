import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1

/-! Exact target and the eight prescribed orientations from reduction PR 168663. -/

namespace W246

abbrev Goal := OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H3_R1.H2
abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool
abbrev Unit := (Fin 16 × Fin 16 × Fin 16) × Bool

def units : List Unit :=
  [((6,7,8),true), ((6,7,9),true), ((6,8,9),false), ((7,8,9),false),
   ((4,5,6),true), ((9,10,11),false), ((11,12,13),true), ((2,3,4),false)]

theorem units_hold {g : Coloring}
    (central : g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false)
    (outer : g 4 5 6 = true ∧ g 9 10 11 = false)
    (last : g 11 12 13 = true ∧ g 2 3 4 = false) :
    ∀ u ∈ units, g u.1.1 u.1.2.1 u.1.2.2 = u.2 := by
  obtain ⟨a,b,c,d⟩ := central
  obtain ⟨e,f⟩ := outer
  obtain ⟨i,j⟩ := last
  intro u hu
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end W246
