import Support

/-!
An arbitrary one-vertex extension is determined by the red neighbors of its
new vertex. If no such extension avoids the two forbidden clique sizes, the
two smaller-clique families cover every neighbor assignment. These are finite
graph statements; no Ramsey growth limit is asserted.
-/

namespace Erdos77Extension

open Erdos77Deletion

variable {V : Type*}

/-- Add a new vertex `none`, whose neighbors are exactly `A`; retain all old edges. -/
def extension (G : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => v ∈ A
    | some v, none => v ∈ A
    | some v, some w => G.Adj v w
  symm := ⟨by
    intro x y h
    cases x with
    | none => cases y <;> exact h
    | some v =>
      cases y with
      | none => exact h
      | some w => exact h.symm⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

@[simp] theorem extension_adj_some (G : SimpleGraph V) (A : Finset V) (v w : V) :
    (extension G A).Adj (some v) (some w) ↔ G.Adj v w := Iff.rfl

@[simp] theorem extension_adj_none_some (G : SimpleGraph V) (A : Finset V) (v : V) :
    (extension G A).Adj none (some v) ↔ v ∈ A := Iff.rfl

@[simp] theorem extension_adj_some_none (G : SimpleGraph V) (A : Finset V) (v : V) :
    (extension G A).Adj (some v) none ↔ v ∈ A := Iff.rfl

/-- A clique containing the new vertex is exactly an old clique inside its neighbor set. -/
theorem extension_isClique_insertNone_iff (G : SimpleGraph V) (A s : Finset V) :
    (extension G A).IsClique (s.insertNone : Set (Option V)) ↔
      G.IsClique (s : Set V) ∧ s ⊆ A := by
  constructor
  · intro h
    constructor
    · intro v hv w hw hvw
      exact (extension_adj_some G A v w).mp
        (h (by simpa using hv) (by simpa using hw) (by simpa using hvw))
    · intro v hv
      exact (extension_adj_none_some G A v).mp
        (h (by simp) (by simpa using hv) (by simp))
  · rintro ⟨hG, hA⟩ x hx y hy hxy
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some w =>
        exact (extension_adj_none_some G A w).mpr (hA (by simpa using hy))
    | some v =>
      cases y with
      | none =>
        exact (extension_adj_some_none G A v).mpr (hA (by simpa using hx))
      | some w =>
        exact (extension_adj_some G A v w).mpr
          (hG (by simpa using hx) (by simpa using hy) (by simpa using hxy))

/-- The size increases by exactly one, with no nonemptiness assumption on the old clique. -/
theorem extension_isNClique_insertNone_iff (G : SimpleGraph V) (A s : Finset V)
    (n : ℕ) :
    (extension G A).IsNClique (n + 1) s.insertNone ↔
      G.IsNClique n s ∧ s ⊆ A := by
  rw [SimpleGraph.isNClique_iff, extension_isClique_insertNone_iff,
    Finset.card_insertNone, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨hG, hA⟩, hc⟩
    exact ⟨⟨hG, by omega⟩, hA⟩
  · rintro ⟨⟨hG, hc⟩, hA⟩
    exact ⟨⟨hG, hA⟩, by omega⟩

/-- A clique avoiding the new vertex is an old clique of the same size. -/
theorem isNClique_eraseNone_of_not_mem (G : SimpleGraph V) (A : Finset V)
    {t : Finset (Option V)} {m : ℕ}
    (ht : (extension G A).IsNClique m t) (hnone : none ∉ t) :
    G.IsNClique m t.eraseNone := by
  refine ⟨?_, ?_⟩
  · intro v hv w hw hvw
    exact (extension_adj_some G A v w).mp
      (ht.isClique (Finset.mem_eraseNone.mp hv) (Finset.mem_eraseNone.mp hw)
        (by simpa using hvw))
  · rw [Finset.card_eraseNone_of_not_mem hnone, ht.card_eq]

/-- Under old clique-freeness, every new forbidden clique is obtained from a
smaller old clique contained in the prescribed neighbor set. -/
theorem extension_isNClique_iff {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (A : Finset V) (t : Finset (Option V)) :
    (extension G A).IsNClique (n + 1) t ↔
      ∃ s : Finset V, G.IsNClique n s ∧ s ⊆ A ∧ s.insertNone = t := by
  classical
  constructor
  · intro ht
    have hnone : none ∈ t := by
      by_contra hn
      exact hG t.eraseNone (isNClique_eraseNone_of_not_mem G A ht hn)
    have heq : t.eraseNone.insertNone = t := by
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hnone]
    have hs : G.IsNClique n t.eraseNone ∧ t.eraseNone ⊆ A :=
      (extension_isNClique_insertNone_iff G A t.eraseNone n).mp
        (by simpa only [heq] using ht)
    exact ⟨t.eraseNone, hs.1, hs.2, heq⟩
  · rintro ⟨s, hs, hA, rfl⟩
    exact (extension_isNClique_insertNone_iff G A s n).mpr ⟨hs, hA⟩

/-- A prescribed extension is clique-free exactly when its neighbor set
contains no smaller clique. -/
theorem extension_cliqueFree_iff {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (A : Finset V) :
    (extension G A).CliqueFree (n + 1) ↔
      ∀ s ⊆ A, ¬ G.IsNClique n s := by
  constructor
  · intro h s hs hc
    exact h s.insertNone ((extension_isNClique_insertNone_iff G A s n).mpr ⟨hc, hs⟩)
  · intro h t ht
    obtain ⟨s, hs, hA, _⟩ := (extension_isNClique_iff hG A t).mp ht
    exact h s hA hs

section Finite

variable [Fintype V] [DecidableEq V]

/-- Complementing the old graph and the new neighbor set complements the whole extension. -/
theorem compl_extension (G : SimpleGraph V) (A : Finset V) :
    (extension G A)ᶜ = extension Gᶜ Aᶜ := by
  ext x y
  cases x <;> cases y <;>
    simp [extension, SimpleGraph.compl_adj]

/-- Local one-vertex saturation forces the smaller-clique families to cover
every assignment of new red neighbors. This only quantifies over extensions
preserving the old graph, not over all graphs at the next cardinality. -/
theorem patterns_cover_of_no_extension {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ A : Finset V,
      ¬ ((extension G A).CliqueFree (n + 1) ∧
        (extension G A)ᶜ.CliqueFree (n + 1))) (A : Finset V) :
    (∃ S ∈ cliquesIn G Finset.univ n, S ⊆ A) ∨
      (∃ T ∈ cliquesIn Gᶜ Finset.univ n, Disjoint T A) := by
  classical
  by_contra h
  apply hExtension A
  constructor
  · apply (extension_cliqueFree_iff hG A).mpr
    intro S hSA hS
    apply h
    exact Or.inl ⟨S, (mem_cliquesIn G Finset.univ S n).mpr
      ⟨Finset.subset_univ S, hS⟩, hSA⟩
  · rw [compl_extension]
    apply (extension_cliqueFree_iff hGc Aᶜ).mpr
    intro T hTA hT
    apply h
    refine Or.inr ⟨T, (mem_cliquesIn Gᶜ Finset.univ T n).mpr
      ⟨Finset.subset_univ T, hT⟩, ?_⟩
    exact Finset.disjoint_left.mpr (fun v hvT hvA =>
      (Finset.mem_compl.mp (hTA hvT)) hvA)

/-- The universal next-order Ramsey property supplies the local extension hypothesis. -/
theorem patterns_cover_of_no_larger_graph {G : SimpleGraph V} {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) (A : Finset V) :
    (∃ S ∈ cliquesIn G Finset.univ n, S ⊆ A) ∨
      (∃ T ∈ cliquesIn Gᶜ Finset.univ n, Disjoint T A) := by
  exact patterns_cover_of_no_extension hG hGc (fun B => hExtension (extension G B)) A

end Finite

end Erdos77Extension

#print axioms Erdos77Extension.extension_isNClique_iff
#print axioms Erdos77Extension.extension_cliqueFree_iff
#print axioms Erdos77Extension.compl_extension
#print axioms Erdos77Extension.patterns_cover_of_no_extension
#print axioms Erdos77Extension.patterns_cover_of_no_larger_graph
