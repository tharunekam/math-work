import W868Draft.NineCoreAttachments
import W868Draft.NonfoldWitness
import W868Draft.NonfoldingLowerReduction

namespace W868.SmallestNonfold

open SimpleGraph Erdos595Research.EndpointQuotient

def ObstructionOrder (n : Nat) : Prop :=
  ∃ T : Fin n → Fin n → Fin n → Prop, Realizable T ∧
    ¬ ∃ f : Fin n → Fin 3, ∀ a b c, T a b c → f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a

def ObstructionSize (m : Nat) : Prop :=
  ∃ (n : Nat) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧ Nat.card G.edgeSet = m ∧ ¬ G.Colorable 4

/-- Extracting the labelled edges of the checked 29-label obstruction
already gives a four-clique-free graph with at most 29 edges requiring
at least five colours. This direction is independent of the catalogue. -/
theorem graph_upper_twenty_nine :
    ∃ (n : Nat) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧ Nat.card G.edgeSet ≤ 29 ∧ ¬ G.Colorable 4 := by
  classical
  by_contra none
  apply does_not_fold
  apply fold_of_small_graph_colourability Triangle realized 29 (by simp)
  intro n G free small
  by_contra hard
  exact none ⟨n,G,free,small,hard⟩

/-- The remaining nine-core finite predicate simultaneously determines the
minimum number of edges in a graph obstruction and the minimum number of
labels in a realizable nonfolding system of triangles. -/
theorem minima_of_positive_nine (checked : W868.NineCover.PositiveNine) :
    IsLeast {m : Nat | ObstructionSize m} 29 ∧ IsLeast {n : Nat | ObstructionOrder n} 29 := by
  have lower {n : Nat} (G : SimpleGraph (Fin n)) (free : G.CliqueFree 4)
      (hard : ¬G.Colorable 4) : 29 ≤ Nat.card G.edgeSet := by
    by_contra small
    exact hard (W868.NineCover.four_colour_of_positive_nine checked G free (by omega))
  obtain ⟨n,G,free,le,hard⟩ := graph_upper_twenty_nine
  refine ⟨⟨⟨n,G,free,Nat.le_antisymm le (lower G free hard),hard⟩,?_⟩,
    ⟨⟨Triangle,realized,does_not_fold⟩,?_⟩⟩
  · rintro m ⟨n,H,hFree,rfl,hHard⟩
    exact lower H hFree hHard
  · rintro k ⟨T,given,bad⟩
    by_contra lt
    apply bad
    apply fold_of_small_graph_colourability T given 28 (by simpa using (show k ≤ 28 by omega))
    intro n H hFree bound
    exact W868.NineCover.four_colour_of_positive_nine checked H hFree bound

end W868.SmallestNonfold

#print axioms W868.SmallestNonfold.graph_upper_twenty_nine
#print axioms W868.SmallestNonfold.minima_of_positive_nine
