import Mathlib

/-!
Selected declarations from taeyool/tetrahedron-turan at
28b83b6f215cb886d2abdc89b33fdae3f17a7e3f. The original project is licensed under
Apache-2.0. See references/tetrahedron-transfer/LICENSE and slices.json.
All declaration bodies below are unchanged. The isolated import checks the
extremal-number definitions on the registered problem's Mathlib version.
-/

namespace FlagAlgebras.Core

variable {n : ℕ}

/-- A computational 3-uniform hypergraph on `Fin n`: a set of 3-element
hyperedges. The counterpart of the 2-graph stack's `Sym2Graph`. -/
structure Sym3Graph (n : ℕ) where
  /-- The hyperedges. -/
  edges : Finset (Finset (Fin n))
  /-- Every hyperedge has exactly three vertices. -/
  edges_valid : ∀ e ∈ edges, e.card = 3

@[ext]
lemma Sym3Graph.ext {G H : Sym3Graph n} (h : G.edges = H.edges) : G = H := by
  cases G
  cases H
  subst h
  rfl

instance : DecidableEq (Sym3Graph n) := fun G H =>
  decidable_of_iff (G.edges = H.edges)
    ⟨fun h => Sym3Graph.ext h, fun h => congrArg Sym3Graph.edges h⟩

/-- All 3-element subsets of `Fin n`, listed computably: the length-3
sublists of the canonical enumeration, as finsets. -/
def allTriples (n : ℕ) : List (Finset (Fin n)) :=
  ((List.finRange n).sublistsLen 3).map List.toFinset

lemma mem_allTriples {e : Finset (Fin n)} :
    e ∈ allTriples n ↔ e.card = 3 := by
  constructor
  · intro he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp ht
    rw [List.toFinset_card_of_nodup (hsub.nodup (List.nodup_finRange n))]
    exact hlen
  · intro hcard
    have hnodup : ((List.finRange n).filter
        fun v => decide (v ∈ e)).Nodup :=
      (List.nodup_finRange n).filter _
    have htf : ((List.finRange n).filter
        fun v => decide (v ∈ e)).toFinset = e := by
      ext v
      simp
    refine List.mem_map.mpr
      ⟨(List.finRange n).filter fun v => decide (v ∈ e),
        List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, htf⟩
    calc ((List.finRange n).filter fun v => decide (v ∈ e)).length
        = ((List.finRange n).filter
            fun v => decide (v ∈ e)).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ = e.card := by rw [htf]
      _ = 3 := hcard

/-- All edge sets over a triple list, by structural recursion — the
kernel-friendly enumeration shape (`List.sublists` at a thousand entries
overflows the kernel stack; this flatMap recursion does not). -/
def edgeSetsOf : List (Finset (Fin n)) → List (Finset (Finset (Fin n)))
  | [] => [∅]
  | t :: ts => (edgeSetsOf ts).flatMap fun E => [E, insert t E]

lemma edgeSetsOf_subset {ts : List (Finset (Fin n))}
    {E : Finset (Finset (Fin n))} (hE : E ∈ edgeSetsOf ts) :
    ∀ e ∈ E, e ∈ ts := by
  induction ts generalizing E with
  | nil =>
    rw [show edgeSetsOf ([] : List (Finset (Fin n))) = [∅] from rfl,
      List.mem_singleton] at hE
    subst hE
    intro e he
    exact absurd he (Finset.notMem_empty e)
  | cons t ts ih =>
    rw [show edgeSetsOf (t :: ts) = (edgeSetsOf ts).flatMap
        (fun E => [E, insert t E]) from rfl, List.mem_flatMap] at hE
    obtain ⟨E', hE', hmem⟩ := hE
    intro e he
    rcases List.mem_cons.mp hmem with rfl | h2
    · exact List.mem_cons_of_mem _ (ih hE' e he)
    · rw [List.mem_singleton] at h2
      subst h2
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hE' e he')

lemma mem_edgeSetsOf {ts : List (Finset (Fin n))}
    {E : Finset (Finset (Fin n))} (hE : ∀ e ∈ E, e ∈ ts) :
    E ∈ edgeSetsOf ts := by
  induction ts generalizing E with
  | nil =>
    rw [show edgeSetsOf ([] : List (Finset (Fin n))) = [∅] from rfl,
      List.mem_singleton]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
      List.not_mem_nil (hE e he)
  | cons t ts ih =>
    rw [show edgeSetsOf (t :: ts) = (edgeSetsOf ts).flatMap
        (fun E => [E, insert t E]) from rfl, List.mem_flatMap]
    by_cases ht : t ∈ E
    · refine ⟨E.erase t, ih fun e he => ?_, ?_⟩
      · have hne := Finset.ne_of_mem_erase he
        rcases List.mem_cons.mp (hE e (Finset.mem_of_mem_erase he)) with
          rfl | h
        · exact absurd rfl hne
        · exact h
      · exact List.mem_cons_of_mem _
          (List.mem_singleton.mpr (Finset.insert_erase ht).symm)
    · refine ⟨E, ih fun e he => ?_, List.mem_cons_self⟩
      rcases List.mem_cons.mp (hE e he) with rfl | h
      · exact absurd he ht
      · exact h

/-- All 3-graphs on `Fin n`, listed computably and kernel-reducibly. -/
def allSym3Graphs (n : ℕ) : List (Sym3Graph n) :=
  (edgeSetsOf (allTriples n)).attach.map fun S =>
    ⟨S.val, fun _ he =>
      mem_allTriples.mp (edgeSetsOf_subset S.property _ he)⟩

lemma mem_allSym3Graphs (G : Sym3Graph n) : G ∈ allSym3Graphs n := by
  have hmem : G.edges ∈ edgeSetsOf (allTriples n) :=
    mem_edgeSetsOf fun e he => mem_allTriples.mpr (G.edges_valid e he)
  exact List.mem_map.mpr ⟨⟨G.edges, hmem⟩, List.mem_attach _ _,
    Sym3Graph.ext rfl⟩

/-- A tetrahedron on a vertex set: every three-subset of some four-set
is an edge. -/
def Sym3Graph.HasTetraSet (G : Sym3Graph n) : Prop :=
  ∃ S : Finset (Fin n), S.card = 4
    ∧ ∀ t ⊆ S, t.card = 3 → t ∈ G.edges

end FlagAlgebras.Core

namespace FlagAlgebras.Core.Tetrahedron.FullSevenConverged

open FlagAlgebras.Core Filter

variable {n : ℕ}

instance : Fintype (Sym3Graph n) :=
  Fintype.ofList (allSym3Graphs n) mem_allSym3Graphs

instance (G : Sym3Graph n) : Decidable G.HasTetraSet :=
  decidable_of_iff
    (∃ S : Finset (Fin n), S.card = 4
      ∧ ∀ t ⊆ S, t.card = 3 → t ∈ G.edges) Iff.rfl

/-- **The extremal number**: the largest edge count of a 3-graph on `n`
vertices in which no four vertices span all four triples. -/
def exTetra (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Sym3Graph n)).filter
    fun G => ¬ G.HasTetraSet).sup fun G => G.edges.card

private lemma filter_nonempty (n : ℕ) :
    ((Finset.univ : Finset (Sym3Graph n)).filter
      fun G => ¬ G.HasTetraSet).Nonempty := by
  refine ⟨⟨∅, fun e he => absurd he (Finset.notMem_empty e)⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rintro ⟨S, hS4, hall⟩
  obtain ⟨t, hts, ht3⟩ :=
    Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  exact absurd (hall t hts ht3) (Finset.notMem_empty t)

/-- Tetra-free edge counts are at most the extremal number. -/
lemma edges_card_le_exTetra {G : Sym3Graph n} (hG : ¬ G.HasTetraSet) :
    G.edges.card ≤ exTetra n := by
  rw [exTetra]
  refine Finset.le_sup (f := fun G : Sym3Graph n => G.edges.card) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩

/-- The extremal number is attained. -/
lemma exists_exTetra (n : ℕ) :
    ∃ G : Sym3Graph n, ¬ G.HasTetraSet ∧ G.edges.card = exTetra n := by
  obtain ⟨G, hmem, hsup⟩ := Finset.exists_mem_eq_sup _ (filter_nonempty n)
    (fun G : Sym3Graph n => G.edges.card)
  exact ⟨G, (Finset.mem_filter.mp hmem).2, hsup.symm⟩

noncomputable def tetraTuranDensity : ℝ :=
  limUnder atTop fun n : ℕ => (exTetra n : ℝ) / (n.choose 3 : ℝ)

end FlagAlgebras.Core.Tetrahedron.FullSevenConverged
