import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Minimal
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace W402.MarkedSaturation

open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {a z : V}

private theorem orient {q : H.Walk a a} (cycle : q.IsCycle)
    (edge : s(a, z) ∈ q.edges) : q.snd = z ∨ q.reverse.snd = z := by
  cases q with
  | nil => simp at edge
  | cons adj tail =>
    rcases (show s(a, z) = s(a, _) ∨ s(a, z) ∈ tail.edges from List.mem_cons.mp edge) with head | interior
    · left
      rw [Walk.snd_cons]
      exact Sym2.congr_right.mp head.symm
    · right
      rw [Walk.snd_reverse, Walk.penultimate_cons_of_not_nil adj tail (Walk.not_nil_of_isCycle_cons cycle)]
      exact (((Walk.cons_isCycle_iff tail adj).mp cycle).1.eq_penultimate_of_mem_edges interior).symm

private theorem cutFirst {q : H.Walk a a} (cycle : q.IsCycle) (first : q.snd = z) :
    ∃ p : H.Walk a z, p.IsPath ∧ s(a, z) ∉ p.edges ∧ p.length + 1 = q.length := by
  cases q with
  | nil => simp at cycle
  | cons adj tail =>
    rw [Walk.snd_cons] at first
    subst z
    obtain ⟨path, absent⟩ := (Walk.cons_isCycle_iff tail adj).mp cycle
    exact ⟨tail.reverse, path.reverse, by simpa only [Walk.edges_reverse, List.mem_reverse] using absent,
      by rw [Walk.length_reverse, Walk.length_cons]⟩

/-- Removing one edge from a cycle either preserves the cycle or leaves a simple path
between its endpoints whose length is one less than the cycle length. -/
theorem cycle_or_path_of_one_new_edge {n : ℕ} (size : 2 < n)
    (old : ∀ e ∈ H.edgeSet, e ≠ s(a, z) → e ∈ G.edgeSet)
    (present : cycleGraph n ⊑ H) :
    cycleGraph n ⊑ G ∨ ∃ p : G.Walk a z, p.IsPath ∧ p.length + 1 = n := by
  classical
  obtain ⟨v, q, cycle, len⟩ := (cycleGraph_isContained_iff size).mp present
  by_cases used : s(a, z) ∈ q.edges
  · right
    have start := q.fst_mem_support_of_mem_edges used
    let r := q.rotate a start
    have rCycle : r.IsCycle := (Walk.isCycle_rotate start).mpr cycle
    have rEdge : s(a, z) ∈ r.edges := (q.rotate_edges a start).perm.mem_iff.mpr used
    have rLen : r.length = n := (q.length_rotate a start).trans len
    have cut : ∃ p : H.Walk a z, p.IsPath ∧ s(a, z) ∉ p.edges ∧ p.length + 1 = n := by
      rcases orient rCycle rEdge with fwd | bwd
      · obtain ⟨p, path, absent, hlen⟩ := cutFirst rCycle fwd
        exact ⟨p, path, absent, hlen.trans rLen⟩
      · obtain ⟨p, path, absent, hlen⟩ := cutFirst rCycle.reverse bwd
        exact ⟨p, path, absent, hlen.trans ((Walk.length_reverse r).trans rLen)⟩
    obtain ⟨p, path, absent, plen⟩ := cut
    have lift (e) (he : e ∈ p.edges) : e ∈ G.edgeSet :=
      old e (p.edges_subset_edgeSet he) (fun same => absent (same ▸ he))
    exact ⟨p.transfer G lift, path.transfer lift, by simpa only [Walk.length_transfer] using plen⟩
  · left
    have lift (e) (he : e ∈ q.edges) : e ∈ G.edgeSet :=
      old e (q.edges_subset_edgeSet he) (fun same => used (same ▸ he))
    exact (cycleGraph_isContained_iff size).mpr
      ⟨v, q.transfer G lift, cycle.transfer lift, (Walk.length_transfer q lift).trans len⟩

private theorem extract_added_cycle (G : SimpleGraph V) (a z : V)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G)
    (added : cycleGraph 4 ⊑ (G ⊔ fromEdgeSet {s(a,z)}) ∨
      cycleGraph 8 ⊑ (G ⊔ fromEdgeSet {s(a,z)}) ∨ cycleGraph 16 ⊑ (G ⊔ fromEdgeSet {s(a,z)})) :
    ∃ p : G.Walk a z, p.IsPath ∧ p.length ∈ ([3, 7, 15] : List ℕ) := by
  let H := G ⊔ fromEdgeSet {s(a,z)}
  have old (e) (inH : e ∈ H.edgeSet) (distinct : e ≠ s(a, z)) : e ∈ G.edgeSet := by
    change e ∈ (G ⊔ fromEdgeSet {s(a, z)}).edgeSet at inH
    rw [edgeSet_sup] at inH
    rcases inH with he | he
    · exact he
    · rw [edgeSet_fromEdgeSet] at he
      exact (distinct he.1).elim
  have extract (n : ℕ) (hn : 2 < n) (added : cycleGraph n ⊑ H) (absent : ¬cycleGraph n ⊑ G)
      (lengths : ∀ k, k + 1 = n → k ∈ ([3, 7, 15] : List ℕ)) :
      ∃ p : G.Walk a z, p.IsPath ∧ p.length ∈ ([3, 7, 15] : List ℕ) := by
    obtain ⟨p, path, len⟩ := (cycle_or_path_of_one_new_edge hn old added).resolve_left absent
    exact ⟨p, path, lengths p.length len⟩
  rcases added with four | eight | sixteen
  · apply extract 4 (by decide) four no4
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · apply extract 8 (by decide) eight no8
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · apply extract 16 (by decide) sixteen no16
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- If the one-mark classification is available, a counterexample with two possible
degree-two vertices contains a path of length three, seven, or fifteen from either
mark to each other vertex to which it is not adjacent. -/
theorem missing_neighbor_has_path [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (oneMark : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (b : V),
      2 ≤ H.degree b → (∀ v, v ≠ b → 3 ≤ H.degree v) →
        cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H ∨ cycleGraph 16 ⊑ H)
    (a b z : V) (different : a ≠ z) (missing : ¬G.Adj a z)
    (minimum : ∀ v, 2 ≤ G.degree v) (other : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    ∃ p : G.Walk a z, p.IsPath ∧ p.length ∈ ([3, 7, 15] : List ℕ) := by
  classical
  let H := G ⊔ fromEdgeSet {s(a, z)}
  have sub : G ≤ H := le_sup_left
  have adj : H.Adj a z := Or.inr ⟨rfl, different⟩
  have inc : G.degree a < H.degree a := by
    apply Finset.card_lt_card
    apply lt_of_le_not_ge
    · intro w hw
      exact (H.mem_neighborFinset a w).mpr (sub ((G.mem_neighborFinset a w).mp hw))
    · intro back
      exact missing ((G.mem_neighborFinset a z).mp (back ((H.mem_neighborFinset a z).mpr adj)))
  have floorB := (minimum b).trans (degree_le_of_le sub)
  have high (v : V) (vb : v ≠ b) : 3 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      have := minimum a
      omega
    · exact (other v va vb).trans (degree_le_of_le sub)
  exact extract_added_cycle G a z no4 no8 no16 (oneMark H b floorB high)

/-- Every finite graph avoiding 4-, 8-, and 16-cycles admits a spanning
supergraph still avoiding them in which each nonedge is spanned by a simple path
of length three, seven, or fifteen. -/
theorem exists_saturated_supergraph [Fintype V] (G : SimpleGraph V)
    (no4 : ¬cycleGraph 4 ⊑ G) (no8 : ¬cycleGraph 8 ⊑ G) (no16 : ¬cycleGraph 16 ⊑ G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ (¬cycleGraph 4 ⊑ H) ∧ (¬cycleGraph 8 ⊑ H) ∧
      (¬cycleGraph 16 ⊑ H) ∧ ∀ a z, a ≠ z → ¬H.Adj a z →
      ∃ p : H.Walk a z, p.IsPath ∧ p.length ∈ ([3, 7, 15] : List ℕ) := by
  classical
  let admissible (K : SimpleGraph V) :=
    G ≤ K ∧ (¬cycleGraph 4 ⊑ K) ∧ (¬cycleGraph 8 ⊑ K) ∧ ¬cycleGraph 16 ⊑ K
  obtain ⟨H, largest⟩ := exists_minimalFor_of_wellFoundedLT admissible
    (fun K : SimpleGraph V => Kᶜ.edgeSet.ncard) ⟨G, le_rfl, no4, no8, no16⟩
  obtain ⟨sub, absent4, absent8, absent16⟩ := largest.prop
  refine ⟨H, sub, absent4, absent8, absent16, ?_⟩
  intro a z distinct missing
  let J := H ⊔ fromEdgeSet {s(a,z)}
  have subJ : H ≤ J := le_sup_left
  have fresh : J.Adj a z := Or.inr ⟨rfl, distinct⟩
  have increase : H < J := lt_of_le_not_ge subJ (fun back => missing (back fresh))
  apply extract_added_cycle H a z absent4 absent8 absent16
  by_contra avoids
  have admiss : admissible J := ⟨sub.trans subJ, fun h => avoids (Or.inl h),
    fun h => avoids (Or.inr (Or.inl h)), fun h => avoids (Or.inr (Or.inr h))⟩
  exact largest.not_lt admiss (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono (compl_lt_compl_iff_lt.mpr increase)))

#print axioms exists_saturated_supergraph
#print axioms cycle_or_path_of_one_new_edge
#print axioms missing_neighbor_has_path

end W402.MarkedSaturation
