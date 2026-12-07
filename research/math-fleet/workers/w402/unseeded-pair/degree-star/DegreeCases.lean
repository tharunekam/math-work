import StarPlacement
import SubcubicGround

/-! Join the degree-sum reduction to the two independently checked rooted cases. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram

theorem place_marks {V : Type*} (edge : V → V → Prop) {a b : V}
    (distinct : a ≠ b) : Nonempty (Placement edge a b initial) := by
  let name (index : Nat) := if index = 0 then a else b
  refine ⟨⟨name, ?_, rfl, rfl, by decide, by decide, ?_⟩⟩
  · intro i j hi hj same
    change i < 2 at hi
    change j < 2 at hj
    by_cases first : i = 0
    · by_cases second : j = 0
      · omega
      · exact (distinct (by simpa only [name, if_pos first, if_neg second] using same)).elim
    · by_cases second : j = 0
      · exact (distinct (by simpa only [name, if_pos second, if_neg first] using same.symm)).elim
      · omega
  · intro i j _ _ present
    simp [initial, adjacent] at present

theorem eliminated_by_degree_cases {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true)
    (distinct : a ≠ b) (apart : ¬ G.Adj a b)
    (highCase : ¬ Nonempty (Placement G.Adj a b star)) : False := by
  rcases subcubic_or_four_neighbors world distinct with
    ⟨order, low⟩ | ⟨center, leaves, first, second, _, four, neighbors⟩
  · exact subcubic_unrealizable world apart order low (place_marks G.Adj distinct)
  · exact highCase (place_four_neighbors distinct first second leaves four neighbors)

end W402.DegreeStar

#print axioms W402.DegreeStar.eliminated_by_degree_cases
