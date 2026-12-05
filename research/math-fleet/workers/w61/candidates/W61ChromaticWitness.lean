import W19UniformRanks
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace W61ChromaticWitness

open Set Ordinal

universe u

/-- Finitely many color classes cannot all have order type strictly
below the full principal order. -/
theorem notColorable {V : Type u} [LinearOrder V] [WellFoundedLT V] [Nonempty V]
    {a : Ordinal.{u}} (hV : typeLT V = ω ^ a) (G : SimpleGraph V)
    (no : ∀ I : Set V, G.IsIndepSet I → typeLT I ≠ typeLT V) (k : ℕ) :
    ¬G.Colorable k := by
  classical
  rintro ⟨c⟩
  have low (i : Fin k) : typeLT (c.colorClass i) < ω ^ a := by
    rw [← hV]
    exact lt_of_le_of_ne (type_set_le _) (no _ (c.isIndepSet_colorClass i))
  obtain ⟨f, _, avoid⟩ :=
    W19UniformRanks.avoidFinite id strictMono_id hV c.colorClass low Finset.univ
  let x := Classical.choice ‹Nonempty V›
  exact avoid x (c (f x)) (Finset.mem_univ _) (c.mem_colorClass (f x))

/-- Finite witnesses to arbitrarily large chromatic number can be chosen
as induced subgraphs. This is the compactness step used before applying a
finite forbidden-induced-subgraph theorem. -/
theorem finite_witness {V : Type u} [LinearOrder V] [WellFoundedLT V] [Nonempty V]
    {a : Ordinal.{u}} (hV : typeLT V = ω ^ a) (G : SimpleGraph V)
    (no : ∀ I : Set V, G.IsIndepSet I → typeLT I ≠ typeLT V) (k : ℕ) :
    ∃ A : Set V, A.Finite ∧ ¬(G.induce A).Colorable k := by
  classical
  by_contra! color
  apply notColorable hV G no k
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro H finite
  let c := Classical.choice (color H.verts finite)
  exact ⟨c, fun h => c.map_rel' (H.adj_sub h)⟩

end W61ChromaticWitness
