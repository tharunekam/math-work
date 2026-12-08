import Capacity

/-! Minimum degrees forced by the two exceptions, and completion of a tight row. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph

def ordinary (d : Diagram) (u : Fin d.size) : Bool :=
  decide ((2 ≤ d.markSet.card ∧ u ∉ d.markSet) ∨
    ∃ v : Fin d.size, d.edge u.val v.val = true ∧
      (v ∈ d.markSet ∨ 4 ≤ (d.knownRow v).card))

def minimum (d : Diagram) (u : Fin d.size) : Nat := if ordinary d u then 3 else 2

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)

theorem marks_two : ∀ i ∈ d.markSet, G.degree (real.name i) = 2 :=
  fun i mem => real.two i (Finset.mem_filter.mp mem).2

theorem minimum_le (u : Fin d.size) : minimum d u ≤ G.degree (real.name u) := by
  have floor := rules.floor (real.name u)
  unfold minimum
  split
  next test =>
    by_contra! lower
    have two : G.degree (real.name u) = 2 := by omega
    unfold ordinary at test
    rcases of_decide_eq_true test with ⟨many,missing⟩ | ⟨v,edge,marked | high⟩
    · have bound := at_most_two_marks real.name (insert u d.markSet) a b (by
        intro j member
        rcases Finset.mem_insert.mp member with same | old
        · subst j
          exact rules.exceptions _ two
        · exact rules.exceptions _ (marks_two real j old))
      rw [Finset.card_insert_of_notMem missing] at bound
      omega
    · exact rules.separated _ _ two (marks_two real v marked) (real.holds u v edge)
    · have upper := rules.near _ _ two (real.holds u v edge)
      have actual := high.trans (Diagram.known_degree_le G real v)
      omega
  next _ => exact floor

theorem spanning_covers (span : d.size = 21) (u : Fin d.size) :
    ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
  intro w _
  have size : Fintype.card V ≤ d.size := by
    rw [span]
    exact rules.cap
  have full : (Finset.univ : Finset (Fin d.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  have member : w ∈ (Finset.univ : Finset (Fin d.size)).map real.name := by
    rw [full]
    exact Finset.mem_univ w
  obtain ⟨j,_,same⟩ := Finset.mem_map.mp member
  exact ⟨j,same⟩

theorem mandatory_edge (u v : Fin d.size)
    (covers : ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (tight : (upperRow d d.markSet u).card ≤ minimum d u)
    (possible : v ∈ upperRow d d.markSet u) : G.Adj (real.name u) (real.name v) := by
  have subset : G.neighborFinset (real.name u) ⊆ (upperRow d d.markSet u).map real.name := by
    intro x member
    have edge := (G.mem_neighborFinset _ _).mp member
    obtain ⟨j,rfl⟩ := covers x edge
    exact Finset.mem_map.mpr ⟨j,actual_in_upper real rules _ (marks_two real) u j edge,rfl⟩
  have same : G.neighborFinset (real.name u) = (upperRow d d.markSet u).map real.name := by
    apply Finset.eq_of_subset_of_card_le subset
    simpa only [Finset.card_map, card_neighborFinset_eq_degree] using tight.trans (minimum_le real rules u)
  apply (G.mem_neighborFinset _ _).mp
  rw [same]
  exact Finset.mem_map.mpr ⟨v,possible,rfl⟩
end

theorem edge_step (order : Nat) (board : PackedBoard) (span : board.size = 21) (u v : Fin board.size)
    (tight : (upperRow board.diagram board.diagram.markSet u).card ≤ minimum board.diagram u)
    (possible : v ∈ upperRow board.diagram board.diagram.markSet u)
    (next : Excluded order (board.addOld u v)) : Excluded order board := by
  intro V _ G _ a b rules maximal placed
  obtain ⟨real⟩ := placed
  have edge := mandatory_edge real rules u v (spanning_covers real rules span u) tight possible
  obtain ⟨extended⟩ := Diagram.real_addOld real u v edge (fun h => h.symm)
  exact next G rules maximal (board.real_old span.le u v extended)

theorem mark_step (order : Nat) (board : PackedBoard) (span : board.size = 21) (u : Fin board.size)
    (upper : (upperRow board.diagram board.diagram.markSet u).card ≤ 2)
    (next : Excluded order (board.confirmTwo u)) : Excluded order board := by
  intro V _ G _ a b rules maximal placed
  obtain ⟨real⟩ := placed
  have bound := degree_le_upper real rules _ (marks_two real) u (spanning_covers real rules span u)
  have two := Nat.le_antisymm (bound.trans upper) (rules.floor _)
  obtain ⟨marked⟩ := Diagram.real_confirmTwo real u two
  exact next G rules maximal (board.real_confirm u marked)

theorem short_row (order : Nat) (board : PackedBoard) (span : board.size = 21) (u : Fin board.size)
    (short : (upperRow board.diagram board.diagram.markSet u).card < minimum board.diagram u) :
    Excluded order board := by
  intro V _ G _ a b rules _ placed
  obtain ⟨real⟩ := placed
  have upper := degree_le_upper real rules _ (marks_two real) u (spanning_covers real rules span u)
  exact (Nat.not_lt_of_ge (minimum_le real rules u)) (upper.trans_lt short)

end W402.LongestPath.Fixed.LocalCertificate.Capacity
