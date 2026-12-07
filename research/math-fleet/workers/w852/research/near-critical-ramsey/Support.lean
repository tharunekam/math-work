import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Positivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77Bounds

/-- An elementary finite Ramsey bound, proved by splitting at a vertex. -/
theorem clique_or_compl_of_card_ge_pow {α : Type*} (G : SimpleGraph α)
    (k l : ℕ) (s : Finset α) (hs : 2 ^ (k + l) ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique k t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique l t) := by
  classical
  induction k generalizing l s with
  | zero => exact Or.inl ⟨∅, Finset.empty_subset _, by simp⟩
  | succ k ihk =>
    induction l generalizing s with
    | zero => exact Or.inr ⟨∅, Finset.empty_subset _, by simp⟩
    | succ l ihl =>
      have hspos : 0 < s.card := lt_of_lt_of_le (by positivity) hs
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hspos
      let a := (s.erase v).filter (G.Adj v)
      let b := (s.erase v).filter (fun w => ¬ G.Adj v w)
      have hab : a.card + b.card = s.card - 1 := by
        dsimp [a, b]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hs' : 2 * 2 ^ (k + l + 1) ≤ s.card := by
        rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, pow_succ] at hs
        simpa only [Nat.mul_comm] using hs
      have hsplit : 2 ^ (k + l + 1) ≤ a.card ∨ 2 ^ (k + l + 1) ≤ b.card := by
        omega
      have has : a ⊆ s := fun w hw =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      have hbs : b ⊆ s := fun w hw =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      rcases hsplit with ha | hb
      · have ha' : 2 ^ (k + (l + 1)) ≤ a.card := by simpa [Nat.add_assoc] using ha
        rcases ihk (l + 1) a ha' with ⟨t, hta, ht⟩ | ⟨t, hta, ht⟩
        · left
          refine ⟨insert v t, Finset.insert_subset hv (hta.trans has), ht.insert ?_⟩
          intro w hw
          exact (Finset.mem_filter.mp (hta hw)).2
        · exact Or.inr ⟨t, hta.trans has, ht⟩
      · have hb' : 2 ^ (k + 1 + l) ≤ b.card := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
        rcases ihl b hb' with ⟨t, htb, ht⟩ | ⟨t, htb, ht⟩
        · exact Or.inl ⟨t, htb.trans hbs, ht⟩
        · right
          refine ⟨insert v t, Finset.insert_subset hv (htb.trans hbs), ht.insert ?_⟩
          intro w hw
          have hw' := Finset.mem_filter.mp (htb hw)
          exact ⟨(Finset.mem_erase.mp hw'.1).1.symm, hw'.2⟩

/-- A concrete witness that the set defining the exact pinned Ramsey number is nonempty. -/
theorem classicalRamsey_witness (k l : ℕ) :
    ∀ G : SimpleGraph (Fin (2 ^ (k + l))),
      (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  intro G
  have h := clique_or_compl_of_card_ge_pow G k l Finset.univ (by simp)
  rcases h with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp ht.not_cliqueFree)
  · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained l).mp ht.not_cliqueFree)

theorem classicalRamsey_le_pow (k l : ℕ) :
    SimpleGraph.classicalRamsey k l ≤ 2 ^ (k + l) := by
  exact Nat.sInf_le (classicalRamsey_witness k l)

theorem diagonalRamsey_le_four_pow (k : ℕ) :
    SimpleGraph.diagonalRamsey k ≤ 4 ^ k := by
  have h := classicalRamsey_le_pow k k
  simpa [SimpleGraph.diagonalRamsey, pow_add, ← mul_pow] using h

theorem le_diagonalRamsey (k : ℕ) : k ≤ SimpleGraph.diagonalRamsey k := by
  unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  apply le_csInf
  · exact ⟨2 ^ (k + k), classicalRamsey_witness k k⟩
  · intro n hn
    rcases hn (⊤ : SimpleGraph (Fin n)) with h | h
    · simpa using Fintype.card_le_of_injective h.some.toEmbedding h.some.toEmbedding.injective
    · simpa using Fintype.card_le_of_injective h.some.toEmbedding h.some.toEmbedding.injective


/-- The minimum defining the exact off-diagonal Ramsey number is attained. -/
theorem classicalRamsey_attained (k l : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.classicalRamsey k l))) :
    (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  have h := Nat.sInf_mem
    (s := {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
        (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ})
    ⟨2 ^ (k + l), classicalRamsey_witness k l⟩
  exact h G

/-- Every smaller order has a graph avoiding the two requested clique sizes. -/
theorem exists_ramseyFree_of_lt {n k l : ℕ}
    (hn : n < SimpleGraph.classicalRamsey k l) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l := by
  classical
  have h : ¬ ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
        (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ :=
    Nat.notMem_of_lt_sInf hn
  obtain ⟨G, hG⟩ := not_forall.mp h
  refine ⟨G, ?_, ?_⟩
  · by_contra hc
    exact hG (Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hc))
  · by_contra hc
    exact hG (Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained l).mp hc))

/-- The attained Ramsey property transports to every sufficiently large finite vertex type. -/
theorem classicalRamsey_property_of_card {α : Type*} [Fintype α] (k l : ℕ)
    (hcard : SimpleGraph.classicalRamsey k l ≤ Fintype.card α) (G : SimpleGraph α) :
    (SimpleGraph.completeGraph (Fin k)).IsContained G ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Gᶜ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (SimpleGraph.classicalRamsey k l)) ≤ Fintype.card α by
      simpa using hcard)
  let f := SimpleGraph.Embedding.comap e G
  rcases classicalRamsey_attained k l (G.comap e) with h | h
  · exact Or.inl (h.trans f.isContained)
  · exact Or.inr (h.trans (SimpleGraph.Embedding.complEquiv f).isContained)

/-- There is no diagonal Ramsey avoider on a vertex type of order at least the threshold. -/
theorem diagonalRamsey_property_of_card {α : Type*} [Fintype α] (k : ℕ)
    (hcard : SimpleGraph.diagonalRamsey k ≤ Fintype.card α) (G : SimpleGraph α) :
    ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  rcases classicalRamsey_property_of_card k k hcard G with h | h
  · exact fun hG => h.not_cliqueFree hG.1
  · exact fun hG => h.not_cliqueFree hG.2

private theorem clique_subset_of_copy {α : Type*} (G : SimpleGraph α)
    (s : Finset α) (k : ℕ)
    (f : SimpleGraph.Copy (SimpleGraph.completeGraph (Fin k)) G)
    (hf : ∀ v, f v ∈ s) :
    ∃ t ⊆ s, G.IsNClique k t := by
  classical
  refine ⟨Finset.univ.map f.toEmbedding, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact hf w
  · simpa using SimpleGraph.isNClique_map_copy_top f

/-- The exact off-diagonal Ramsey threshold works inside any finite vertex subset. -/
theorem clique_or_compl_of_classicalRamsey_le_card {α : Type*}
    (G : SimpleGraph α) (k l : ℕ) (s : Finset α)
    (hs : SimpleGraph.classicalRamsey k l ≤ s.card) :
    (∃ t ⊆ s, G.IsNClique k t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique l t) := by
  classical
  have hcard : SimpleGraph.classicalRamsey k l ≤ Fintype.card (s : Set α) := by
    simpa using hs
  rcases classicalRamsey_property_of_card k l hcard (G.induce (s : Set α)) with h | h
  · left
    exact clique_subset_of_copy G s k
      ((SimpleGraph.Embedding.induce (s : Set α)).toCopy.comp h.some)
      (fun v => (h.some v).property)
  · right
    exact clique_subset_of_copy Gᶜ s l
      ((SimpleGraph.Embedding.complEquiv
        (SimpleGraph.Embedding.induce (G := G) (s : Set α))).toCopy.comp h.some)
      (fun v => (h.some v).property)

/-- A critical diagonal avoider exists one vertex below the Ramsey threshold. -/
theorem exists_critical_graph {k : ℕ} (hk : 0 < k) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k - 1)),
      G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  apply exists_ramseyFree_of_lt
  change SimpleGraph.diagonalRamsey k - 1 < SimpleGraph.diagonalRamsey k
  have h := le_diagonalRamsey k
  omega


end Erdos77Bounds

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

namespace Erdos77Deletion

variable {V : Type*}

/-- Remove at most one vertex per forbidden nonempty set. -/
theorem exists_subset_avoiding_family (s : Finset V) (F : Finset (Finset V))
    (hF : ∀ e ∈ F, e.Nonempty) :
    ∃ t ⊆ s, (∀ e ∈ F, ¬ e ⊆ t) ∧ s.card ≤ t.card + F.card := by
  classical
  let pick : {e // e ∈ F} → V := fun e => Classical.choose (hF e.1 e.2)
  have hpick (e : {e // e ∈ F}) : pick e ∈ e.1 :=
    Classical.choose_spec (hF e.1 e.2)
  let D : Finset V := F.attach.image pick
  refine ⟨s \ D, Finset.sdiff_subset, ?_, ?_⟩
  · intro e he het
    let x : {e // e ∈ F} := ⟨e, he⟩
    have hmem : pick x ∈ s \ D := het (hpick x)
    have hD : pick x ∈ D :=
      Finset.mem_image.mpr ⟨x, Finset.mem_attach F x, rfl⟩
    exact (Finset.mem_sdiff.mp hmem).2 hD
  · have hD : D.card ≤ F.card := by
      calc
        D.card ≤ F.attach.card := Finset.card_image_le
        _ = F.card := Finset.card_attach
    exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hD _)

/-- All cliques of the requested size inside a fixed finite vertex set. -/
noncomputable def cliquesIn (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact s.powerset.filter (G.IsNClique k)

theorem mem_cliquesIn (G : SimpleGraph V) (s e : Finset V) (k : ℕ) :
    e ∈ cliquesIn G s k ↔ e ⊆ s ∧ G.IsNClique k e := by
  classical
  simp [cliquesIn]

/-- Clique-only alteration, with the number of actual cliques as its cost. -/
theorem exists_subset_no_clique (G : SimpleGraph V) (s : Finset V) {k : ℕ}
    (hk : 0 < k) :
    ∃ t ⊆ s, (∀ e ⊆ t, ¬ G.IsNClique k e) ∧
      s.card ≤ t.card + (cliquesIn G s k).card := by
  classical
  have hnonempty : ∀ e ∈ cliquesIn G s k, e.Nonempty := by
    intro e he
    have hc := ((mem_cliquesIn G s e k).mp he).2.card_eq
    exact Finset.card_pos.mp (hc ▸ hk)
  obtain ⟨t, hts, havoid, hcard⟩ :=
    exists_subset_avoiding_family s (cliquesIn G s k) hnonempty
  refine ⟨t, hts, ?_, hcard⟩
  intro e het he
  exact havoid e ((mem_cliquesIn G s e k).mpr ⟨het.trans hts, he⟩) het

/-- A Ramsey bound on clique-free subsets gives an exact finite alteration bound. -/
theorem card_le_bound_add_clique_count (G : SimpleGraph V) (s : Finset V)
    {k A : ℕ} (hk : 0 < k)
    (hbound : ∀ t ⊆ s, (∀ e ⊆ t, ¬ G.IsNClique k e) → t.card ≤ A) :
    s.card ≤ A + (cliquesIn G s k).card := by
  obtain ⟨t, hts, hfree, hcard⟩ := exists_subset_no_clique G s hk
  exact hcard.trans (Nat.add_le_add_right (hbound t hts hfree) _)

end Erdos77Deletion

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

/-!
# Finite common-neighborhood moments for Erdős 77

Exact double counts and the coupled degree-moment inequality used in
`strategy.md`. These lemmas do not assert a limit for Ramsey numbers.
-/

open scoped BigOperators

namespace Erdos77Moments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common neighbors of a tuple, with repeated coordinates allowed. -/
def commonTuple (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (t : Fin q → V) : Finset V :=
  Finset.univ.filter (fun v => ∀ i, G.Adj (t i) v)

/-- The common neighbors of a finite vertex set. -/
def commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∀ u ∈ S, G.Adj u v)

omit [DecidableEq V] in
@[simp] theorem mem_commonTuple (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (t : Fin q → V) (v : V) :
    v ∈ commonTuple G t ↔ ∀ i, G.Adj (t i) v := by
  simp [commonTuple]

@[simp] theorem mem_commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    v ∈ commonFinset G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonFinset]

/-- The number of ordered `q`-tuples drawn from a finite set. -/
theorem card_tuples_mem (S : Finset V) (q : ℕ) :
    ((Finset.univ : Finset (Fin q → V)).filter (fun t => ∀ i, t i ∈ S)).card =
      S.card ^ q := by
  let e : {t : Fin q → V // ∀ i, t i ∈ S} ≃ (Fin q → S) :=
    { toFun := fun t i => ⟨t.1 i, t.2 i⟩
      invFun := fun t => ⟨fun i => (t i).1, fun i => (t i).2⟩
      left_inv := fun t => by rfl
      right_inv := fun t => by rfl }
  calc
    _ = Fintype.card {t : Fin q → V // ∀ i, t i ∈ S} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin q → S) := Fintype.card_congr e
    _ = S.card ^ q := by simp

/-- Finite incidence counting, with the two sides interchanged. -/
theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    (∑ a ∈ s, (t.filter (P a)).card) =
      ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem subset_commonTuple_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (t : Fin q → V) (S : Finset V) :
    S ⊆ commonTuple G t ↔ ∀ i, t i ∈ commonFinset G S := by
  simp only [Finset.subset_iff, mem_commonTuple, mem_commonFinset]
  constructor
  · intro h i u hu
    exact (h hu i).symm
  · intro h u hu i
    exact (h i u hu).symm

/-- Exact first common-neighborhood moment over all ordered tuples. -/
theorem sum_commonTuple_card (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (∑ t : Fin q → V, (commonTuple G t).card) =
      ∑ v : V, G.degree v ^ q := by
  unfold commonTuple
  rw [sum_card_filter_swap]
  apply Finset.sum_congr rfl
  intro v hv
  have hfilter :
      ((Finset.univ : Finset (Fin q → V)).filter (fun t => ∀ i, G.Adj (t i) v)) =
      Finset.univ.filter (fun t : Fin q → V => ∀ i, t i ∈ G.neighborFinset v) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact forall_congr' (fun i => G.adj_comm (t i) v)
  rw [hfilter, card_tuples_mem, SimpleGraph.card_neighborFinset_eq_degree]

/-- Exact clique-family moment. The family may be any finite collection of vertex sets. -/
theorem sum_family_in_commonTuple (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (F : Finset (Finset V)) :
    (∑ t : Fin q → V, (F.filter (fun S => S ⊆ commonTuple G t)).card) =
      ∑ S ∈ F, (commonFinset G S).card ^ q := by
  rw [sum_card_filter_swap]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [subset_commonTuple_iff]
  exact card_tuples_mem (commonFinset G S) q

/-- The two color degrees sum to the number of other vertices. -/
theorem degree_add_compl_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  rw [G.degree_compl]
  exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v))

/-- Coupled degree convexity in an integer form, without divisions. -/
theorem coupled_degree_moment (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) * (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) := by
  calc
    _ = ∑ _v : V, (Fintype.card V - 1) ^ q := by simp
    _ ≤ ∑ v : V, 2 ^ (q - 1) * (G.degree v ^ q + Gᶜ.degree v ^ q) := by
      apply Finset.sum_le_sum
      intro v hv
      have h := add_pow_le (Nat.zero_le (G.degree v)) (Nat.zero_le (Gᶜ.degree v)) q
      rwa [degree_add_compl_degree] at h
    _ = _ := by rw [Finset.mul_sum]

/-- The degree lower bound expressed as the combined tuple-neighborhood count. -/
theorem coupled_commonTuple_moment (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) * (∑ t : Fin q → V,
        ((commonTuple G t).card + (commonTuple Gᶜ t).card)) := by
  rw [Finset.sum_add_distrib, sum_commonTuple_card, sum_commonTuple_card,
    ← Finset.sum_add_distrib]
  exact coupled_degree_moment G q

/-- A uniform common-neighborhood bound controls the exact family moment. -/
theorem family_moment_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (q B : ℕ) (F : Finset (Finset V))
    (hB : ∀ S ∈ F, (commonFinset G S).card ≤ B) :
    (∑ S ∈ F, (commonFinset G S).card ^ q) ≤ F.card * B ^ q := by
  calc
    _ ≤ ∑ _S ∈ F, B ^ q := by
      exact Finset.sum_le_sum (fun S hS => Nat.pow_le_pow_left (hB S hS) q)
    _ = _ := by simp

/-- Sum a finite deletion estimate over all common-neighborhood tuples. -/
theorem sum_commonTuple_le_of_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (q A B : ℕ) (F : Finset (Finset V))
    (hdelete : ∀ t : Fin q → V,
      (commonTuple G t).card ≤ A + (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (hB : ∀ S ∈ F, (commonFinset G S).card ≤ B) :
    (∑ t : Fin q → V, (commonTuple G t).card) ≤
      A * Fintype.card V ^ q + F.card * B ^ q := by
  calc
    _ ≤ ∑ t : Fin q → V,
        (A + (F.filter (fun S => S ⊆ commonTuple G t)).card) := by
      exact Finset.sum_le_sum (fun t _ => hdelete t)
    _ = A * Fintype.card V ^ q + ∑ S ∈ F, (commonFinset G S).card ^ q := by
      rw [Finset.sum_add_distrib, sum_family_in_commonTuple]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (family_moment_le_card_mul G q B F hB) _

/-- The integer `p=1` coupled Ramsey moment bound, from finite deletion estimates.

The families represent cliques of each color, but the theorem only needs the
displayed deletion and common-neighborhood hypotheses. -/
theorem coupled_moment_of_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (q A B : ℕ) (F H : Finset (Finset V))
    (hred : ∀ t : Fin q → V,
      (commonTuple G t).card ≤ A + (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (hblue : ∀ t : Fin q → V,
      (commonTuple Gᶜ t).card ≤ A + (H.filter (fun S => S ⊆ commonTuple Gᶜ t)).card)
    (hFred : ∀ S ∈ F, (commonFinset G S).card ≤ B)
    (hHblue : ∀ S ∈ H, (commonFinset Gᶜ S).card ≤ B) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) *
        (2 * A * Fintype.card V ^ q + (F.card + H.card) * B ^ q) := by
  have hr := sum_commonTuple_le_of_deletion G q A B F hred hFred
  have hb := sum_commonTuple_le_of_deletion Gᶜ q A B H hblue hHblue
  have hsum :
      (∑ t : Fin q → V, ((commonTuple G t).card + (commonTuple Gᶜ t).card)) ≤
      2 * A * Fintype.card V ^ q + (F.card + H.card) * B ^ q := by
    rw [Finset.sum_add_distrib]
    calc
      _ ≤ (A * Fintype.card V ^ q + F.card * B ^ q) +
          (A * Fintype.card V ^ q + H.card * B ^ q) := Nat.add_le_add hr hb
      _ = _ := by
        rw [two_mul, Nat.add_mul, Nat.add_mul]
        ac_rfl
  exact (coupled_commonTuple_moment G q).trans (Nat.mul_le_mul_left _ hsum)


end Erdos77Moments

namespace Erdos77Finite

open Erdos77Deletion Erdos77Moments

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
theorem cliquesIn_eq_filter_univ (G : SimpleGraph V) (u : Finset V) (s : ℕ) :
    cliquesIn G u s = (cliquesIn G Finset.univ s).filter (fun S => S ⊆ u) := by
  classical
  ext S
  simp [cliquesIn, and_comm]

omit [Fintype V] [DecidableEq V] in
/-- Exact Ramsey attainment bounds a subset avoiding the two forbidden sizes. -/
theorem card_le_ramsey_pred (G : SimpleGraph V) (u : Finset V) (s k : ℕ)
    (hred : ∀ t ⊆ u, ¬ G.IsNClique s t) (hblue : Gᶜ.CliqueFree k) :
    u.card ≤ SimpleGraph.classicalRamsey s k - 1 := by
  by_contra h
  have hR : SimpleGraph.classicalRamsey s k ≤ u.card := by omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s k u hR with
    ⟨t, htu, ht⟩ | ⟨t, _, ht⟩
  · exact hred t htu ht
  · exact hblue t ht

open scoped Classical in
/-- The clique-only deletion estimate with its Ramsey threshold discharged. -/
theorem clique_deletion_ramsey (G : SimpleGraph V) (s k : ℕ) (hs : 0 < s)
    (hblue : Gᶜ.CliqueFree k) (u : Finset V) :
    u.card ≤ (SimpleGraph.classicalRamsey s k - 1) +
      ((cliquesIn G Finset.univ s).filter (fun S => S ⊆ u)).card := by
  rw [← cliquesIn_eq_filter_univ]
  apply card_le_bound_add_clique_count G u hs
  intro t _ ht
  exact card_le_ramsey_pred G t s k ht hblue

/-- Exact off-diagonal Ramsey numbers bound the common neighborhood of a clique. -/
theorem clique_common_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {s k : ℕ} (hsk : s ≤ k) (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k)
    (S : Finset V) (hS : S ∈ cliquesIn G Finset.univ s) :
    (commonFinset G S).card ≤ SimpleGraph.classicalRamsey (k - s) k - 1 := by
  have hs := ((mem_cliquesIn G Finset.univ S s).mp hS).2
  apply Erdos77Common.common_card_le_of_ramsey_bound
    (a := s) (b := k - s) (k := k)
    (by simpa only [Nat.add_sub_of_le hsk] using hG) hGc hs
  · intro u hu v hv
    exact (mem_commonFinset G S v).mp hv u hu
  · intro hc
    apply Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (k - s) k
      (commonFinset G S)
    omega

/-- A closed integer moment inequality for actual two-color Ramsey avoiders.
All deletion and common-neighborhood hypotheses are proved above. -/
theorem coupled_ramsey_clique_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k q : ℕ) (hs : 0 < s) (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) *
        (2 * (SimpleGraph.classicalRamsey s k - 1) * Fintype.card V ^ q +
          ((cliquesIn G Finset.univ s).card + (cliquesIn Gᶜ Finset.univ s).card) *
            (SimpleGraph.classicalRamsey (k - s) k - 1) ^ q) := by
  classical
  apply coupled_moment_of_deletion G q
    (SimpleGraph.classicalRamsey s k - 1)
    (SimpleGraph.classicalRamsey (k - s) k - 1)
    (cliquesIn G Finset.univ s) (cliquesIn Gᶜ Finset.univ s)
  · intro t
    exact clique_deletion_ramsey G s k hs hGc _
  · intro t
    exact clique_deletion_ramsey Gᶜ s k hs (by simpa using hG) _
  · exact clique_common_bound G hsk hG hGc
  · exact clique_common_bound Gᶜ hsk hGc (by simpa using hG)

omit [DecidableEq V] in
/-- A set of at least two vertices cannot be a clique in both colors. -/
theorem cliquesIn_disjoint_compl (G : SimpleGraph V) {s : ℕ} (hs : 2 ≤ s) :
    Disjoint (cliquesIn G Finset.univ s) (cliquesIn Gᶜ Finset.univ s) := by
  classical
  apply Finset.disjoint_left.mpr
  intro S hS hSc
  have hr := ((mem_cliquesIn G Finset.univ S s).mp hS).2
  have hb := ((mem_cliquesIn Gᶜ Finset.univ S s).mp hSc).2
  have hcard : 1 < S.card := by rw [hr.card_eq]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  exact (hb.isClique hu hv huv).2 (hr.isClique hu hv huv)

/-- The combined clique census is bounded by the number of vertex subsets. -/
theorem clique_census_le_choose (G : SimpleGraph V) {s : ℕ} (hs : 2 ≤ s) :
    (cliquesIn G Finset.univ s).card + (cliquesIn Gᶜ Finset.univ s).card ≤
      (Fintype.card V).choose s := by
  classical
  rw [← Finset.card_union_of_disjoint (cliquesIn_disjoint_compl G hs)]
  have hsub : cliquesIn G Finset.univ s ∪ cliquesIn Gᶜ Finset.univ s ⊆
      Finset.univ.powersetCard s := by
    intro S hS
    rcases Finset.mem_union.mp hS with hr | hb
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ((mem_cliquesIn G Finset.univ S s).mp hr).2.card_eq⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ((mem_cliquesIn Gᶜ Finset.univ S s).mp hb).2.card_eq⟩
  simpa using Finset.card_le_card hsub

/-- A purely numerical necessary condition for an actual Ramsey avoider. -/
theorem coupled_ramsey_binomial_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (s k q : ℕ) (hs : 2 ≤ s) (hsk : s ≤ k)
    (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree k) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) *
        (2 * (SimpleGraph.classicalRamsey s k - 1) * Fintype.card V ^ q +
          (Fintype.card V).choose s *
            (SimpleGraph.classicalRamsey (k - s) k - 1) ^ q) := by
  exact (coupled_ramsey_clique_bound G s k q (by omega) hsk hG hGc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (clique_census_le_choose G hs)) _))

end Erdos77Finite

#print axioms Erdos77Finite.clique_common_bound
#print axioms Erdos77Finite.coupled_ramsey_clique_bound
#print axioms Erdos77Finite.clique_census_le_choose
#print axioms Erdos77Finite.coupled_ramsey_binomial_bound
