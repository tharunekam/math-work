import Mathlib.Combinatorics.SimpleGraph.Finite

namespace W402.EdgeMinimal

open SimpleGraph

/-- Outside the named vertices there are at most |V|-|A| additional neighbors. -/
theorem named_neighbor_bound {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    (covers : ∀ y, G.Adj (f x) (f y) → y ∈ allowed) :
    G.degree (f x) ≤ allowed.card + (Fintype.card V - Fintype.card A) := by
  classical
  let named : Finset V := Finset.univ.map f
  have inclusion : G.neighborFinset (f x) ⊆ allowed.map f ∪ namedᶜ := by
    intro z hz
    by_cases inside : z ∈ named
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp inside
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨y, covers y ((G.mem_neighborFinset _ _).mp hz), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr inside)
  calc
    G.degree (f x) = (G.neighborFinset (f x)).card := rfl
    _ ≤ (allowed.map f ∪ namedᶜ).card := Finset.card_le_card inclusion
    _ ≤ (allowed.map f).card + (namedᶜ).card := Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_compl, Finset.card_map, named, Finset.card_univ]

theorem degree_shortage {bad : Prop} {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ y, y ∉ allowed → G.Adj (f x) (f y) → bad)
    (short : allowed.card + (bound - Fintype.card A) < minimum) : bad := by
  classical
  by_contra avoids
  have covers (y : A) (edge : G.Adj (f x) (f y)) : y ∈ allowed := by
    by_contra absent
    exact avoids (impossible y absent edge)
  have atMost := named_neighbor_bound G f x allowed covers
  omega

/-- If removing one named possibility from the budget exhausts it, the
edge is forced in every counterexample. -/
theorem forced_neighbor {bad : Prop} {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x y : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ z, z ∉ allowed → G.Adj (f x) (f z) → bad)
    (short : (allowed.erase y).card + (bound - Fintype.card A) < minimum)
    (avoids : ¬ bad) : G.Adj (f x) (f y) := by
  by_contra absent
  apply avoids (degree_shortage G f x (allowed.erase y) floor cap ?_ short)
  intro z excluded edge
  by_cases same : z = y
  · exact False.elim (absent (same ▸ edge))
  · apply impossible z _ edge
    intro inside
    exact excluded (Finset.mem_erase.mpr ⟨same,inside⟩)

#print axioms named_neighbor_bound
#print axioms degree_shortage
#print axioms forced_neighbor

end W402.EdgeMinimal
