import BoundaryReduction
import SingleDefect

namespace W402

open SimpleGraph

/-- If all external edges of a nonempty side leave through a single edge,
at most one old mark in the side suffices to close the induction. When the
inner contact is left with degree one, remove that vertex as well. -/
theorem one_bridge_side {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (s : Set V) [DecidablePred (· ∈ s)] (z : s) (v : V) (outside : v ∉ s)
    (exits : ∀ x : s, ∀ y, G.Adj x.val y → y ∉ s → x = z ∧ y = v)
    (marks : (M.filter fun x => x ∈ s).card ≤ 1)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x ∉ M, 3 ≤ G.degree x)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → Dyadic H) :
    Dyadic G := by
  classical
  let H := G.induce s
  have fewer : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := v) outside
  have closed (x : s) (xz : x ≠ z) : G.neighborSet x.val ⊆ s := by
    intro y adj
    by_contra away
    exact xz (exits x y adj away).1
  by_cases ample : 2 ≤ H.degree z
  · apply one_boundary_reduction V G M smaller s z fewer ample closed _ floor ordinary
    exact (Finset.card_le_card (show (M.filter fun x => x ∈ s ∧ x ≠ z.val) ⊆
      M.filter (fun x => x ∈ s) from fun _ hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩)).trans marks
  · have loss : G.degree z.val ≤ H.degree z + 1 := by
      apply loss_at_most_one G s z v
      intro y adj diff
      by_contra away
      exact diff (exits z y adj away).2
    have minimum := floor z.val
    have positive : 0 < H.degree z := by omega
    have smallDegree : H.degree z ≤ 2 := by omega
    have zmem : z.val ∈ M := by
      by_contra absent
      have bound := ordinary z.val absent
      omega
    have other (x : s) (xz : x ≠ z) : 3 ≤ H.degree x := by
      have same : H.degree x = G.degree x.val :=
        SimpleGraph.degree_induce_of_neighborSet_subset (closed x xz)
      rw [same]
      apply ordinary
      intro inM
      have one := Finset.card_le_one.mp marks x.val
        (Finset.mem_filter.mpr ⟨inM,x.property⟩) z.val
        (Finset.mem_filter.mpr ⟨zmem,z.property⟩)
      exact xz (Subtype.ext one)
    obtain ⟨k,hk,cycle⟩ := delete_small_defect H z positive smallDegree other
      (fun X _ J _ S lo lt few min rest => smaller X J S lo (lt.trans fewer) few min rest)
    exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

set_option maxHeartbeats 1500000 in
/-- One side of a vertex separation reduces whether the separating vertex
has one internal neighbor or several. -/
theorem cut_side_reduce {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (s : Set V) [DecidablePred (· ∈ s)] (v other : V) (outside : v ∉ s)
    (witness : other ∉ s) (distinct : other ≠ v)
    (closed : ∀ x : s, ∀ y, G.Adj x.val y → y ∉ s → y = v)
    (entry : ∃ x : s, G.Adj v x.val) (marks : (M.filter fun x => x ∈ s).card ≤ 1)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x ∉ M, 3 ≤ G.degree x)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → Dyadic H) :
    Dyadic G := by
  classical
  let side : Set V := insert v s
  -- Use the same subtype enumeration as the abstract separation lemma.
  let : Fintype side := Subtype.fintype (· ∈ side)
  let H := G.induce side
  let cut : side := ⟨v,Set.mem_insert _ _⟩
  have smallerSide : Fintype.card side < Fintype.card V :=
    Fintype.card_subtype_lt (x := other) (by simpa [side,distinct] using witness)
  have interior (x : side) (different : x ≠ cut) : x.val ∈ s :=
    (Set.mem_insert_iff.mp x.property).resolve_left (fun eq => different (Subtype.ext eq))
  by_cases ample : 2 ≤ H.degree cut
  · apply one_boundary_reduction V G M smaller side cut smallerSide ample _ _ floor ordinary
    · intro x xcut y adj
      by_cases ys : y ∈ s
      · exact Set.mem_insert_of_mem _ ys
      · exact Set.mem_insert_iff.mpr (Or.inl (closed ⟨x.val,interior x xcut⟩ y adj ys))
    · refine (Finset.card_le_card ?_).trans marks
      intro x hx
      obtain ⟨xm,xside,xcut⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨xm,(Set.mem_insert_iff.mp xside).resolve_left xcut⟩
  · obtain ⟨z,zedge⟩ := entry
    let embed (x : s) : side := ⟨x.val,Set.mem_insert_of_mem _ x.property⟩
    have card : (H.neighborFinset cut).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      omega
    apply one_bridge_side G M s z v outside _ marks floor ordinary smaller
    intro x y adj away
    have eq := closed x y adj away
    subst y
    have first : embed x ∈ H.neighborFinset cut :=
      (H.mem_neighborFinset _ _).mpr adj.symm
    have second : embed z ∈ H.neighborFinset cut :=
      (H.mem_neighborFinset _ _).mpr zedge
    have same := Finset.card_le_one.mp card (embed x) first (embed z) second
    have values : x.val = z.val := congrArg (fun t : side => t.val) same
    exact ⟨Subtype.ext values,rfl⟩

end W402
