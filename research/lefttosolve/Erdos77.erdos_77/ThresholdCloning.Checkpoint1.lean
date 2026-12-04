import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option

/-!
A joined clone of a vertex copies all its adjacencies and is joined to the
original vertex. Its new forbidden cliques are exactly the smaller cliques
through that vertex. These lemmas do not assert a Ramsey asymptotic limit.
-/

namespace Erdos77Research

variable {V W : Type*}

/-- A new vertex `none` copies `v` and is adjacent to `some v`. -/
def joinedClone (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) :=
  G.comap (fun x => x.getD v) ⊔ SimpleGraph.edge none (some v)

@[simp] theorem joinedClone_adj_some (G : SimpleGraph V) (v a b : V) :
    (joinedClone G v).Adj (some a) (some b) ↔ G.Adj a b := by
  simp [joinedClone, SimpleGraph.sup_adj, SimpleGraph.edge_adj]

@[simp] theorem joinedClone_adj_none_some (G : SimpleGraph V) (v a : V) :
    (joinedClone G v).Adj none (some a) ↔ G.Adj v a ∨ a = v := by
  simp [joinedClone, SimpleGraph.sup_adj, SimpleGraph.edge_adj]

/-- Pulling back a graph cannot create a clique absent from the original graph. -/
theorem cliqueFree_comap_of_cliqueFree {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree n) (f : W → V) : (G.comap f).CliqueFree n := by
  classical
  intro t ht
  have hi : Set.InjOn f (t : Set W) := by
    intro x hx y hy hxy
    by_contra hne
    have hadj : G.Adj (f x) (f y) := ht.isClique hx hy hne
    exact hadj.ne hxy
  apply hG (t.image f)
  refine ⟨?_, (Finset.card_image_of_injOn hi).trans ht.card_eq⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact ht.isClique hx hy (fun hxy => hab (congrArg f hxy))

/-- The other color receives an unjoined clone. -/
theorem compl_joinedClone (G : SimpleGraph V) (v : V) :
    (joinedClone G v)ᶜ = Gᶜ.comap (fun x => x.getD v) := by
  ext a b
  cases a <;> cases b <;>
    simp [SimpleGraph.compl_adj, joinedClone, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, ne_comm, and_comm]

/-- Cloning with a selected edge color preserves clique-freeness in the other color. -/
theorem compl_joinedClone_cliqueFree {G : SimpleGraph V} {n : ℕ}
    (hG : Gᶜ.CliqueFree n) (v : V) : (joinedClone G v)ᶜ.CliqueFree n := by
  rw [compl_joinedClone]
  exact cliqueFree_comap_of_cliqueFree hG _

/-- A clique through `v` extends by its joined clone, and this describes every
clique containing both copies. -/
theorem joinedClone_isClique_insertNone_iff (G : SimpleGraph V) (v : V)
    (s : Finset V) (hv : v ∈ s) :
    (joinedClone G v).IsClique (s.insertNone : Set (Option V)) ↔
      G.IsClique (s : Set V) := by
  constructor
  · intro h a ha b hb hab
    exact (joinedClone_adj_some G v a b).mp
      (h (by simpa using ha) (by simpa using hb) (by simpa using hab))
  · intro h a ha b hb hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b =>
        apply (joinedClone_adj_none_some G v b).mpr
        by_cases hbv : b = v
        · exact Or.inr hbv
        · exact Or.inl (h hv (by simpa using hb) (Ne.symm hbv))
    | some a =>
      cases b with
      | none =>
        apply SimpleGraph.Adj.symm
        apply (joinedClone_adj_none_some G v a).mpr
        by_cases hav : a = v
        · exact Or.inr hav
        · exact Or.inl (h hv (by simpa using ha) (Ne.symm hav))
      | some b =>
        exact (joinedClone_adj_some G v a b).mpr
          (h (by simpa using ha) (by simpa using hb) (by simpa using hab))

theorem joinedClone_isNClique_insertNone_iff (G : SimpleGraph V) (v : V)
    (s : Finset V) (hv : v ∈ s) (n : ℕ) :
    (joinedClone G v).IsNClique (n + 1) s.insertNone ↔ G.IsNClique n s := by
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff,
    joinedClone_isClique_insertNone_iff G v s hv, Finset.card_insertNone]
  simp

end Erdos77Research

#print axioms Erdos77Research.joinedClone_isNClique_insertNone_iff
#print axioms Erdos77Research.compl_joinedClone_cliqueFree
