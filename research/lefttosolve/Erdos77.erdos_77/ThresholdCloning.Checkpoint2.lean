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
    simp [SimpleGraph.compl_adj, joinedClone, SimpleGraph.edge_adj, ne_comm, and_comm]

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

/-- In a graph without `(n+1)`-cliques, every `(n+1)`-clique created by a
joined clone is uniquely obtained from an `n`-clique through the original vertex. -/
theorem joinedClone_isNClique_iff {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (v : V) (t : Finset (Option V)) :
    (joinedClone G v).IsNClique (n + 1) t ↔
      ∃ s : Finset V, v ∈ s ∧ G.IsNClique n s ∧ s.insertNone = t := by
  classical
  constructor
  · intro ht
    have hbase := cliqueFree_comap_of_cliqueFree hG (fun x : Option V => x.getD v)
    have ht' : (G.comap (fun x : Option V => x.getD v) ⊔
        SimpleGraph.edge none (some v)).IsNClique (n + 1) t := ht
    have hnone : none ∈ t := hbase.mem_of_sup_edge_isNClique ht'
    have hv : some v ∈ t :=
      hbase.mem_of_sup_edge_isNClique (SimpleGraph.edge_comm .. ▸ ht')
    have heq : t.eraseNone.insertNone = t := by
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hnone]
    refine ⟨t.eraseNone, Finset.mem_eraseNone.mpr hv, ?_, heq⟩
    apply (joinedClone_isNClique_insertNone_iff G v t.eraseNone
      (Finset.mem_eraseNone.mpr hv) n).mp
    simpa only [heq] using ht
  · rintro ⟨s, hv, hs, rfl⟩
    exact (joinedClone_isNClique_insertNone_iff G v s hv n).mpr hs

/-- The chosen color remains clique-free exactly when the cloned vertex is in
no clique one vertex smaller. -/
theorem joinedClone_cliqueFree_iff {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (v : V) :
    (joinedClone G v).CliqueFree (n + 1) ↔
      ∀ s : Finset V, v ∈ s → ¬ G.IsNClique n s := by
  constructor
  · intro h s hv hs
    exact h s.insertNone ((joinedClone_isNClique_insertNone_iff G v s hv n).mpr hs)
  · intro h t ht
    obtain ⟨s, hv, hs, _⟩ := (joinedClone_isNClique_iff hG v t).mp ht
    exact h s hv hs

open scoped Classical in
/-- An exact finite-family identity for the forbidden cliques created by cloning. -/
theorem joinedClone_cliqueFinset_eq [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (v : V) :
    (joinedClone G v).cliqueFinset (n + 1) =
      ((G.cliqueFinset n).filter (fun s => v ∈ s)).map
        (Finset.insertNone : Finset V ↪o Finset (Option V)).toEmbedding := by
  classical
  ext t
  simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.mem_map, Finset.mem_filter]
  constructor
  · intro ht
    obtain ⟨s, hv, hs, heq⟩ := (joinedClone_isNClique_iff hG v t).mp ht
    exact ⟨s, ⟨hs, hv⟩, heq⟩
  · rintro ⟨s, ⟨hs, hv⟩, heq⟩
    exact (joinedClone_isNClique_iff hG v t).mpr ⟨s, hv, hs, heq⟩

open scoped Classical in
/-- The number of new forbidden cliques equals the number of smaller cliques
through the cloned vertex, with no multiplicity or inequality loss. -/
theorem card_joinedClone_cliqueFinset [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (v : V) :
    ((joinedClone G v).cliqueFinset (n + 1)).card =
      ((G.cliqueFinset n).filter (fun s => v ∈ s)).card := by
  rw [joinedClone_cliqueFinset_eq hG v, Finset.card_map]

/-- If no two-color avoider exists after adding one vertex, each old vertex
must occur in a smaller clique of the chosen color. -/
theorem exists_clique_through_vertex_of_no_extension {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) (v : V) :
    ∃ s : Finset V, v ∈ s ∧ G.IsNClique n s := by
  classical
  by_contra h
  have hlocal : ∀ s : Finset V, v ∈ s → ¬ G.IsNClique n s := by
    intro s hv hs
    exact h ⟨s, hv, hs⟩
  exact hExtension (joinedClone G v)
    ⟨(joinedClone_cliqueFree_iff hG v).mpr hlocal,
      compl_joinedClone_cliqueFree hGc v⟩

/-- Every vertex of an avoider at the last possible order lies in a smaller
clique of each color. The no-extension assumption concerns actual finite graphs,
not any asymptotic or unproved Ramsey theorem. -/
theorem both_colors_cover_of_no_extension {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) (v : V) :
    (∃ s : Finset V, v ∈ s ∧ G.IsNClique n s) ∧
      (∃ t : Finset V, v ∈ t ∧ Gᶜ.IsNClique n t) := by
  refine ⟨exists_clique_through_vertex_of_no_extension hG hGc hExtension v, ?_⟩
  exact exists_clique_through_vertex_of_no_extension hGc (by simpa using hG) hExtension v

end Erdos77Research

#print axioms Erdos77Research.joinedClone_isNClique_insertNone_iff
#print axioms Erdos77Research.compl_joinedClone_cliqueFree
#print axioms Erdos77Research.joinedClone_isNClique_iff
#print axioms Erdos77Research.joinedClone_cliqueFree_iff
#print axioms Erdos77Research.card_joinedClone_cliqueFinset
#print axioms Erdos77Research.both_colors_cover_of_no_extension
