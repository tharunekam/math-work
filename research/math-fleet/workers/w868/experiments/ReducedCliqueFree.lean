import Mathlib.Combinatorics.SimpleGraph.Clique
import W868Draft.ReducedFiniteRetract

namespace W868.ReducedGraphs

open Filter

theorem reduced_cliqueFree {I : Type*} {V : I → Type*} (D : Filter I) [D.NeBot]
    (G : ∀ i, SimpleGraph (V i)) (n : ℕ) (free : ∀ i, (G i).CliqueFree n) :
    (reduced D G).CliqueFree n := by
  classical
  by_contra bad
  obtain ⟨copy⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp bad
  have one (a b : Fin n) : ∀ᶠ i in D, a ≠ b →
      (G i).Adj (representative D (copy a) i) (representative D (copy b) i) := by
    by_cases eq : a=b
    · exact Filter.Eventually.of_forall (fun _ h => (h eq).elim)
    · exact (copy.toHom.map_adj eq).mono (fun _ hi _ => hi)
  have all : ∀ᶠ i in D, ∀ a b : Fin n, a ≠ b →
      (G i).Adj (representative D (copy a) i) (representative D (copy b) i) :=
    eventually_all.mpr (fun a => eventually_all.mpr (one a))
  obtain ⟨i,hi⟩ := all.exists
  let f : SimpleGraph.completeGraph (Fin n) →g G i :=
    ⟨fun a => representative D (copy a) i,fun {a b} h => hi a b h⟩
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    exact (hi a b ne).ne eq
  exact (SimpleGraph.not_cliqueFree_iff_top_isContained n).mpr ⟨f.toCopy inj⟩ (free i)

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.reduced_cliqueFree
