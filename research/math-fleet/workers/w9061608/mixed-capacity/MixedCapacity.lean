import ForcedEdges

/-! Degree bounds with unnamed vertices and checked endpoints of maximum paths. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph
attribute [local instance] Classical.decEq

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)

private noncomputable def remaining {k : Nat} (name : Fin k ↪ V) : Finset V := by
  classical
  exact Finset.univ \ (Finset.univ.map name)

private theorem remaining_bound : (remaining real.name).card ≤ 21 - d.size := by
  classical
  unfold remaining
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using
    Nat.sub_le_sub_right rules.cap d.size

private theorem neighbor_cover_with_unseen (u : Fin d.size) :
    G.neighborFinset (real.name u) ⊆
      (upperRow d d.markSet u).map real.name ∪ remaining real.name := by
  classical
  intro w member
  by_cases named : w ∈ (Finset.univ : Finset (Fin d.size)).map real.name
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp named
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,
      actual_in_upper real rules _ (marks_two real) u j ((G.mem_neighborFinset _ _).mp member),rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,named⟩)

private theorem size_with_unseen (u : Fin d.size) :
    ((upperRow d d.markSet u).map real.name ∪ remaining real.name).card ≤
      (upperRow d d.markSet u).card + (21 - d.size) := by
  classical
  exact (Finset.card_union_le _ _).trans (by
    rw [Finset.card_map]
    exact Nat.add_le_add_left (remaining_bound real rules) _)

theorem degree_with_unseen (u : Fin d.size) :
    G.degree (real.name u) ≤ (upperRow d d.markSet u).card + (21 - d.size) := by
  classical
  have cover := Finset.card_le_card (neighbor_cover_with_unseen real rules u)
  rw [card_neighborFinset_eq_degree] at cover
  exact cover.trans (size_with_unseen real rules u)

theorem mandatory_with_unseen (u v : Fin d.size)
    (tight : (upperRow d d.markSet u).card + (21 - d.size) ≤ minimum d u)
    (possible : v ∈ upperRow d d.markSet u) : G.Adj (real.name u) (real.name v) := by
  classical
  have same : G.neighborFinset (real.name u) =
      (upperRow d d.markSet u).map real.name ∪ remaining real.name := by
    apply Finset.eq_of_subset_of_card_le (neighbor_cover_with_unseen real rules u)
    rw [card_neighborFinset_eq_degree]
    exact (size_with_unseen real rules u).trans (tight.trans (minimum_le real rules u))
  apply (G.mem_neighborFinset _ _).mp
  rw [same]
  exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,possible,rfl⟩)

end

def allowance (d : Diagram) (n : Nat) (u : Fin d.size) (fronts : List (List Nat)) : Nat :=
  if d.exposed n u.val fronts then 0 else 21 - d.size

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)
    (n : Nat) (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n)

private theorem endpoint_covers (u : Fin d.size) (fronts : List (List Nat))
    (hit : d.exposed n u.val fronts = true) :
    ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
  intro w edge
  obtain ⟨j,_,same⟩ := Diagram.cover_exposed_endpoint real n u fronts hit maximal edge
  exact ⟨j,same⟩

theorem mixed_upper (u : Fin d.size) (fronts : List (List Nat)) :
    G.degree (real.name u) ≤ (upperRow d d.markSet u).card + allowance d n u fronts := by
  cases hit : d.exposed n u.val fronts with
  | false => simpa [allowance, hit] using degree_with_unseen real rules u
  | true =>
    simpa [allowance, hit] using
      degree_le_upper real rules _ (marks_two real) u (endpoint_covers real n maximal u fronts hit)

theorem mixed_mandatory (u v : Fin d.size) (fronts : List (List Nat))
    (tight : (upperRow d d.markSet u).card + allowance d n u fronts ≤ minimum d u)
    (possible : v ∈ upperRow d d.markSet u) : G.Adj (real.name u) (real.name v) := by
  cases hit : d.exposed n u.val fronts with
  | false =>
    apply mandatory_with_unseen real rules u v _ possible
    simpa [allowance, hit] using tight
  | true =>
    apply mandatory_edge real rules u v (endpoint_covers real n maximal u fronts hit) _ possible
    simpa [allowance, hit] using tight
end

theorem mixed_edge_step (n : Nat) (b : PackedBoard) (cap : b.size ≤ 21) (u v : Fin b.size)
    (fronts : List (List Nat))
    (tight : (upperRow b.diagram b.diagram.markSet u).card + allowance b.diagram n u fronts ≤ minimum b.diagram u)
    (possible : v ∈ upperRow b.diagram b.diagram.markSet u) (next : Excluded n (b.addOld u v)) :
    Excluded n b := by
  intro V _ G _ a c rules maximal placed
  obtain ⟨real⟩ := placed
  have edge := mixed_mandatory real rules n maximal u v fronts tight possible
  obtain ⟨child⟩ := Diagram.real_addOld real u v edge (fun h => h.symm)
  exact next G rules maximal (b.real_old cap u v child)

theorem mixed_mark_step (n : Nat) (b : PackedBoard) (u : Fin b.size) (fronts : List (List Nat))
    (tight : (upperRow b.diagram b.diagram.markSet u).card + allowance b.diagram n u fronts ≤ 2)
    (next : Excluded n (b.confirmTwo u)) : Excluded n b := by
  intro V _ G _ a c rules maximal placed
  obtain ⟨real⟩ := placed
  have cap := mixed_upper real rules n maximal u fronts
  have two := Nat.le_antisymm (cap.trans tight) (rules.floor _)
  obtain ⟨child⟩ := Diagram.real_confirmTwo real u two
  exact next G rules maximal (b.real_confirm u child)

theorem mixed_short_row (n : Nat) (b : PackedBoard) (u : Fin b.size) (fronts : List (List Nat))
    (short : (upperRow b.diagram b.diagram.markSet u).card + allowance b.diagram n u fronts < minimum b.diagram u) :
    Excluded n b := by
  intro V _ G _ a c rules maximal placed
  obtain ⟨real⟩ := placed
  exact (Nat.not_lt_of_ge (minimum_le real rules u)) ((mixed_upper real rules n maximal u fronts).trans_lt short)

theorem many_marks (n : Nat) (b : PackedBoard) (many : 2 < b.diagram.markSet.card) : Excluded n b := by
  intro V _ G _ a c rules _ placed
  obtain ⟨real⟩ := placed
  have bound := at_most_two_marks real.name b.diagram.markSet a c
    (fun i mem => rules.exceptions _ (marks_two real i mem))
  exact (Nat.not_lt_of_ge bound) many

theorem adjacent_marks (n : Nat) (b : PackedBoard) (u v : Fin b.size)
    (hu : u ∈ b.diagram.markSet) (hv : v ∈ b.diagram.markSet)
    (edge : b.diagram.edge u.val v.val = true) : Excluded n b := by
  intro V _ G _ a c rules _ placed
  obtain ⟨real⟩ := placed
  exact rules.separated _ _ (marks_two real u hu) (marks_two real v hv) (real.holds u v edge)

theorem adjacent_large (n : Nat) (b : PackedBoard) (u v : Fin b.size)
    (hu : 4 ≤ (b.diagram.knownRow u).card) (hv : 4 ≤ (b.diagram.knownRow v).card)
    (edge : b.diagram.edge u.val v.val = true) : Excluded n b := by
  intro V _ G _ a c rules _ placed
  obtain ⟨real⟩ := placed
  exact rules.independent _ _ (hu.trans (Diagram.known_degree_le G real u))
    (hv.trans (Diagram.known_degree_le G real v)) (real.holds u v edge)

theorem marked_near_large (n : Nat) (b : PackedBoard) (u v : Fin b.size)
    (hu : u ∈ b.diagram.markSet) (hv : 4 ≤ (b.diagram.knownRow v).card)
    (edge : b.diagram.edge u.val v.val = true) : Excluded n b := by
  intro V _ G _ a c rules _ placed
  obtain ⟨real⟩ := placed
  have cap := rules.near _ _ (marks_two real u hu) (real.holds u v edge)
  have lower := hv.trans (Diagram.known_degree_le G real v)
  omega

end W402.LongestPath.Fixed.LocalCertificate.Capacity
