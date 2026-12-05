import HallNineInside3
import HallNineInside4
import HallNineOutside3
import HallNineOutside4

namespace MO515077.HallNine

open OppositeParity MeetInMiddle

theorem exact_x₁ : At x₁ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.si,.t,.t,.t]
  · intro k hk
    exact separate nbr symmetric color4 root4 cut_x₁ (by omega)

theorem exact_x₂ : At x₂ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t,.si]
  · intro k hk
    exact separate nbr symmetric color4 root4 cut_x₂ (by omega)

theorem exact_x₃ : At x₃ 9 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t,.s]
  · intro k hk
    exact separate nbr symmetric color4 root4 cut_x₃ (by omega)

theorem exact_y₁ : At y₁ 8 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.si,.t,.t]
  · intro k hk
    exact separate nbr symmetric color3 root3 cut_y₁ (by omega)

theorem exact_y₂ : At y₂ 8 := by
  constructor
  · exact spelled one [.s,.ti,.ti,.ti,.ti,.s,.t,.t]
  · intro k hk
    exact separate nbr symmetric color3 root3 cut_y₂ (by omega)

theorem aboveEight_z₁ : ¬ Walk one z₁ 8 :=
  separate nbr symmetric color4 root4 cut_z₁ (by decide)

theorem aboveEight_z₂ : ¬ Walk one z₂ 8 :=
  separate nbr symmetric color4 root4 cut_z₂ (by decide)

theorem aboveEight_z₃ : ¬ Walk one z₃ 8 :=
  separate nbr symmetric color4 root4 cut_z₃ (by decide)

theorem aboveEight_z₄ : ¬ Walk one z₄ 8 :=
  separate nbr symmetric color4 root4 cut_z₄ (by decide)

theorem aboveEight_z₅ : ¬ Walk one z₅ 8 :=
  separate nbr symmetric color4 root4 cut_z₅ (by decide)

theorem aboveEight_z₆ : ¬ Walk one z₆ 8 :=
  separate nbr symmetric color4 root4 cut_z₆ (by decide)

theorem aboveEight_z₇ : ¬ Walk one z₇ 8 :=
  separate nbr symmetric color4 root4 cut_z₇ (by decide)

/-- For these three distinct level-nine points the only possible level-eight
predecessors are y₁ and y₂. Each possible predecessor actually occurs. -/
theorem neighbors_at_eight {x y : Mat} (hx : x = x₁ ∨ x = x₂ ∨ x = x₃)
    (hxy : y ∈ nbr x) (hy : Walk one y 8) : y = y₁ ∨ y = y₂ := by
  rcases hx with rfl|rfl|rfl
  · change y ∈ [z₁,z₂,z₃,y₁] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact False.elim (aboveEight_z₁ hy)
    · exact False.elim (aboveEight_z₂ hy)
    · exact False.elim (aboveEight_z₃ hy)
    · exact Or.inl rfl
  · change y ∈ [y₂,y₁,z₄,z₅] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact False.elim (aboveEight_z₄ hy)
    · exact False.elim (aboveEight_z₅ hy)
  · change y ∈ [y₁,y₂,z₆,z₇] at hxy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxy
    rcases hxy with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (aboveEight_z₆ hy)
    · exact False.elim (aboveEight_z₇ hy)

theorem distinct_upper : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by decide
theorem distinct_lower : y₁ ≠ y₂ := by decide

theorem actual_predecessors : y₁ ∈ nbr x₁ ∧ y₂ ∈ nbr x₂ ∧ y₂ ∈ nbr x₃ := by decide

#print axioms neighbors_at_eight
#print axioms exact_x₁
#print axioms exact_x₂
#print axioms exact_x₃
#print axioms exact_y₁
#print axioms exact_y₂

end MO515077.HallNine
