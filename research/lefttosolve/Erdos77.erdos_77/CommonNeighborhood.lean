import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos77Common

variable {V : Type*} [DecidableEq V]

/-- Completely joined disjoint cliques combine, with their sizes added exactly. -/
theorem union_isNClique_of_cross {G : SimpleGraph V} {s t : Finset V} {a b : ℕ}
    (hs : G.IsNClique a s) (ht : G.IsNClique b t)
    (hcross : ∀ u ∈ s, ∀ v ∈ t, G.Adj u v) :
    G.IsNClique (a + b) (s ∪ t) := by
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun v hvS hvT =>
    (hcross v hvS v hvT).ne rfl
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hs.isClique hu hv huv
    · exact hcross u hu v hv
    · exact (hcross v hv u hu).symm
    · exact ht.isClique hu hv huv
  · rw [Finset.card_union_of_disjoint hd, hs.card_eq, ht.card_eq]

/-- A clique's common neighborhood cannot contain a clique that completes it
to a forbidden larger clique. -/
theorem no_clique_subset_common {G : SimpleGraph V} {s c : Finset V} {a b : ℕ}
    (hG : G.CliqueFree (a + b)) (hs : G.IsNClique a s)
    (hcross : ∀ u ∈ s, ∀ v ∈ c, G.Adj u v) :
    ∀ t ⊆ c, ¬ G.IsNClique b t := by
  intro t htc ht
  exact hG (s ∪ t) (union_isNClique_of_cross hs ht
    (fun u hu v hv => hcross u hu v (htc hv)))

/-- Combine common-neighborhood clique exclusion with any proved finite
Ramsey threshold. The threshold hypothesis can be supplied by exact Ramsey
attainment; no asymptotic assumption is involved. -/
theorem common_card_le_of_ramsey_bound {G : SimpleGraph V} {s c : Finset V}
    {a b k B : ℕ} (hG : G.CliqueFree (a + b)) (hGc : Gᶜ.CliqueFree k)
    (hs : G.IsNClique a s) (hcross : ∀ u ∈ s, ∀ v ∈ c, G.Adj u v)
    (hRamsey : B < c.card →
      (∃ t ⊆ c, G.IsNClique b t) ∨ (∃ t ⊆ c, Gᶜ.IsNClique k t)) :
    c.card ≤ B := by
  by_contra h
  rcases hRamsey (Nat.lt_of_not_ge h) with ⟨t, htc, ht⟩ | ⟨t, _, ht⟩
  · exact no_clique_subset_common hG hs hcross t htc ht
  · exact hGc t ht

end Erdos77Common

#print axioms Erdos77Common.union_isNClique_of_cross
#print axioms Erdos77Common.no_clique_subset_common
#print axioms Erdos77Common.common_card_le_of_ramsey_bound
