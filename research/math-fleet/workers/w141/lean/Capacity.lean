import ExactGrowth

namespace W141

open SimpleGraph

/-- Four distinct known neighbor names exhaust the neighbors of a degree-four vertex. -/
theorem oldNeighborIds_eq_of_four {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4) :
    oldNeighborIds G xs fallback c = known := by
  obtain ⟨ys, _, _, count, _⟩ := name_new_neighbors G xs hx c
  refine (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [oldNeighborIds_count G xs hx fallback c, full]
  omega

theorem no_additional_neighbor {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4)
    {i : ℕ} (hi : i < xs.length) (absent : i ∉ known) :
    ¬ G.Adj c (named xs fallback i) := by
  intro h
  have mem := (oldNeighborIds_spec G xs fallback c i).mpr ⟨hi, h⟩
  rw [oldNeighborIds_eq_of_four G xs hx fallback c degree sub full] at mem
  exact absent mem

end W141
