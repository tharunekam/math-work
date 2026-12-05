import LeafSparse

/-! Vertex and incidence counts outside the closed two-ball. At order at most
twenty, the exterior consists of three independent vertices. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (v : V)

def exterior : Finset V :=
  Finset.univ \ insert v (G.neighborFinset v ∪ secondLayer G v)

theorem mem_exterior {w : V} :
    w ∈ exterior G v ↔ Away G v w ∧ w ∉ secondLayer G v := by
  simp [exterior, Away, not_or, and_assoc]

theorem exterior_card (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    (exterior G v).card = Fintype.card V - 17 := by
  rw [exterior, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    closed_ball_card G v regular square triangle]

private theorem region_degree_sum (x : V) (N : Finset V)
    (partition : (secondLayer G v).filter (G.Adj x) ∪
      (exterior G v).filter (G.Adj x) = N) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = N.card := by
  have separate : Disjoint ((secondLayer G v).filter (G.Adj x)) ((exterior G v).filter (G.Adj x)) := by
    apply Finset.disjoint_left.mpr
    intro y h u
    exact ((mem_exterior G v).mp (Finset.mem_filter.mp u).1).2 (Finset.mem_filter.mp h).1
  rw [degreeIn_eq_card, degreeIn_eq_card, ← Finset.card_union_of_disjoint separate, partition]

theorem leaf_nonparent_degree (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    {x : V} (hx : x ∈ secondLayer G v) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = 3 := by
  obtain ⟨p, ⟨vp, px⟩, unique⟩ := parents_unique G v square hx
  have sum := region_degree_sum G v x ((G.neighborFinset x).erase p) (by
    ext y
    constructor
    · intro belongs
      have toErase (out : Away G v y) (adj : G.Adj x y) : y ∈ (G.neighborFinset x).erase p := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, (G.mem_neighborFinset x y).mpr adj⟩
        rintro rfl
        exact out.2 vp
      rcases Finset.mem_union.mp belongs with l | u
      · obtain ⟨h, e⟩ := Finset.mem_filter.mp l
        exact toErase (layer_away G v triangle h) e
      · obtain ⟨h, e⟩ := Finset.mem_filter.mp u
        exact toErase ((mem_exterior G v).mp h).1 e
    · intro belongs
      obtain ⟨yp, adj⟩ := Finset.mem_erase.mp belongs
      have xy := (G.mem_neighborFinset x y).mp adj
      by_cases l : y ∈ secondLayer G v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l, xy⟩)
      · have apart : Away G v y := by
          refine ⟨?_, ?_⟩
          · intro equal
            exact (layer_away G v triangle hx).2 (equal ▸ xy.symm)
          · intro vy
            exact yp (unique y ⟨vy, xy.symm⟩)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(mem_exterior G v).mpr ⟨apart, l⟩, xy⟩))
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p).mpr px.symm),
    card_neighborFinset_eq_degree, regular x] at sum
  exact sum

theorem outside_degree (regular : ∀ x, G.degree x = 4) {x : V} (hx : x ∈ exterior G v) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = 4 := by
  obtain ⟨outside, far⟩ := (mem_exterior G v).mp hx
  have sum := region_degree_sum G v x (G.neighborFinset x) (by
    ext y
    constructor
    · intro belongs
      rcases Finset.mem_union.mp belongs with h | h <;>
        exact (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp h).2
    · intro belongs
      have xy := (G.mem_neighborFinset x y).mp belongs
      by_cases l : y ∈ secondLayer G v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l, xy⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨(mem_exterior G v).mpr ⟨⟨?_, ?_⟩, l⟩, xy⟩
        · rintro rfl
          exact outside.2 xy.symm
        · intro vy
          exact far ((layer_membership G v).mpr ⟨outside.1, y, vy, xy.symm⟩))
  rwa [card_neighborFinset_eq_degree, regular x] at sum

theorem exterior_balance (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (eight : ¬cycleGraph 8 ⊑ G) (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (order : Fintype.card V ≤ 20) :
    (exterior G v).card = 3 ∧ incidence G (exterior G v) (exterior G v) = 0 ∧
      incidence G (secondLayer G v) (secondLayer G v) = 24 := by
  let L := secondLayer G v
  let U := exterior G v
  have twelve : L.card = 12 := twelve_leaves G v regular square
  have exteriorSize : U.card = Fintype.card V - 17 := exterior_card G v regular square triangle
  have first : incidence G L L + incidence G L U = 36 := by
    unfold incidence
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ L, 3 := Finset.sum_congr rfl (fun x hx => leaf_nonparent_degree G v regular square triangle hx)
      _ = 36 := by simp [twelve]
  have second : incidence G U L + incidence G U U = 4 * U.card := by
    unfold incidence
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ U, 4 := Finset.sum_congr rfl (fun x hx => outside_degree G v regular hx)
      _ = 4 * U.card := by simp [mul_comm]
  rw [incidence_symm G U L] at second
  have sparse : incidence G L L ≤ 24 := secondLayer_incidence G v regular square eight triangle
  change U.card = 3 ∧ incidence G U U = 0 ∧ incidence G L L = 24
  omega

end

end W141.LeafPaths
