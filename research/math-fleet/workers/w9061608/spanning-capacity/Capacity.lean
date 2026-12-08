import LocalRules

/-! Upper bounds for actual degrees on the named part of a longest path.
    A forced degree-two vertex can restrict the admissible degrees of its neighbors. -/
namespace W402.LongestPath.Fixed.LocalCertificate.Capacity
open SimpleGraph

def blocked (d : Diagram) (forced : Finset (Fin d.size)) (v : Fin d.size) : Bool :=
  decide ((v ∈ forced ∧ 2 ≤ (d.knownRow v).card) ∨
    (3 ≤ (d.knownRow v).card ∧ ∃ w : Fin d.size, d.edge v.val w.val = true ∧
      (w ∈ forced ∨ 4 ≤ (d.knownRow w).card)))

def upperRow (d : Diagram) (forced : Finset (Fin d.size)) (u : Fin d.size) : Finset (Fin d.size) :=
  Finset.univ.filter fun v => d.edge u.val v.val = true ∨ d.edge v.val u.val = true ∨
    (u ≠ v ∧ blocked d forced v = false ∧
      (W402.EndpointMasks.forbiddenEndpoints d.neighbors u.val).testBit v.val = false)

def promote (d : Diagram) (active forced : Finset (Fin d.size)) : Finset (Fin d.size) :=
  forced ∪ active.filter (fun u => (upperRow d forced u).card ≤ 2)

def inferred (d : Diagram) (active : Finset (Fin d.size)) : Nat → Finset (Fin d.size)
  | 0 => d.markSet
  | k+1 => promote d active (inferred d active k)

def Dead (d : Diagram) (active forced : Finset (Fin d.size)) : Prop :=
  (∃ u ∈ active, (upperRow d forced u).card < 2) ∨ 2 < forced.card ∨
  (∃ u ∈ forced, ∃ v ∈ forced, d.edge u.val v.val = true) ∨
  (∃ u ∈ forced, ∃ v : Fin d.size, d.edge u.val v.val = true ∧ 4 ≤ (d.knownRow v).card)

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (rules : Restrictions G a b)

theorem actual_in_upper (forced : Finset (Fin d.size))
    (two : ∀ i ∈ forced, G.degree (real.name i) = 2) (u v : Fin d.size)
    (edge : G.Adj (real.name u) (real.name v)) : v ∈ upperRow d forced u := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases forward : d.edge u.val v.val = true
  · exact Or.inl forward
  · by_cases reverse : d.edge v.val u.val = true
    · exact Or.inr (Or.inl reverse)
    · have backward : d.edge v.val u.val = false := by
        cases state : d.edge v.val u.val <;> simp_all
      have longer := Diagram.degree_after_edge G real v u backward edge.symm
      have safe : blocked d forced v = false := by
        cases test : blocked d forced v with
        | false => rfl
        | true =>
          unfold blocked at test
          have check := of_decide_eq_true test
          exfalso
          rcases check with ⟨mem, lower⟩ | ⟨lower, w, known, mem | high⟩
          · have exactDegree := two v mem
            omega
          · have upper := rules.near _ _ (two w mem) (real.holds v w known).symm
            omega
          · have hv : 4 ≤ G.degree (real.name v) := by omega
            have hw := high.trans (Diagram.known_degree_le G real w)
            exact False.elim (rules.independent _ _ hv hw (real.holds v w known))
      have adj : G.Adj (d.label real (real.name u) u.val) (d.label real (real.name u) v.val) := by
        simpa only [Diagram.label, dif_pos u.isLt, dif_pos v.isLt] using edge
      exact Or.inr (Or.inr ⟨fun same => edge.ne (congrArg real.name same), safe,
        Diagram.real_target_survives_cycles G real (real.name u) u.isLt rules.free adj⟩)

theorem degree_le_upper (forced : Finset (Fin d.size))
    (two : ∀ i ∈ forced, G.degree (real.name i) = 2) (u : Fin d.size)
    (covers : ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w) :
    G.degree (real.name u) ≤ (upperRow d forced u).card := by
  have subset : G.neighborFinset (real.name u) ⊆ (upperRow d forced u).map real.name := by
    intro w mem
    have edge := (G.mem_neighborFinset _ _).mp mem
    obtain ⟨j, rfl⟩ := covers w edge
    exact Finset.mem_map.mpr ⟨j,actual_in_upper real rules forced two u j edge,rfl⟩
  have bound := Finset.card_le_card subset
  simpa only [card_neighborFinset_eq_degree, Finset.card_map] using bound

theorem inferred_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (k : Nat) : ∀ i ∈ inferred d active k, G.degree (real.name i) = 2 := by
  induction k with
  | zero =>
    intro i mem
    exact real.two i (Finset.mem_filter.mp mem).2
  | succ k ih =>
    intro i mem
    rcases Finset.mem_union.mp mem with old | added
    · exact ih i old
    · obtain ⟨eligible, cap⟩ := Finset.mem_filter.mp added
      have upper := degree_le_upper real rules _ ih i (covers i eligible)
      exact Nat.le_antisymm (upper.trans cap) (rules.floor _)

def insertBound (d : Diagram) (active forced : Finset (Fin d.size)) (u : Fin d.size) :
    Finset (Fin d.size) :=
  if u ∈ active ∧ (upperRow d forced u).card ≤ 2 then insert u forced else forced

def namedBounds (d : Diagram) (active : Finset (Fin d.size)) (vertices : List (Fin d.size)) :
    Finset (Fin d.size) := vertices.foldl (insertBound d active) d.markSet

theorem inserted_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (vertices : List (Fin d.size)) (forced : Finset (Fin d.size))
    (known : ∀ i ∈ forced, G.degree (real.name i) = 2) :
    ∀ i ∈ vertices.foldl (insertBound d active) forced, G.degree (real.name i) = 2 := by
  induction vertices generalizing forced with
  | nil => exact known
  | cons u rest ih =>
    apply ih
    intro i mem
    by_cases yes : u ∈ active ∧ (upperRow d forced u).card ≤ 2
    · rw [insertBound, if_pos yes] at mem
      rcases Finset.mem_insert.mp mem with same | before
      · subst i
        have bound := degree_le_upper real rules forced known u (covers u yes.1)
        exact Nat.le_antisymm (bound.trans yes.2) (rules.floor _)
      · exact known i before
    · rw [insertBound, if_neg yes] at mem
      exact known i mem

theorem named_two (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (vertices : List (Fin d.size)) : ∀ i ∈ namedBounds d active vertices, G.degree (real.name i) = 2 :=
  inserted_two real rules active covers vertices d.markSet (fun i mem => real.two i (Finset.mem_filter.mp mem).2)

theorem dead_of_real_impossible (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (f : Finset (Fin d.size)) (two : ∀ i ∈ f, G.degree (real.name i) = 2)
    (dead : Dead d active f) : False := by
  rcases dead with ⟨u,mem,cap⟩ | many | ⟨u,hu,v,hv,edge⟩ | ⟨u,hu,v,edge,high⟩
  · have upper := degree_le_upper real rules f two u (covers u mem)
    exact (Nat.not_lt_of_ge (rules.floor _)) (upper.trans_lt cap)
  · have bound := at_most_two_marks real.name f a b (fun i hi => rules.exceptions _ (two i hi))
    exact (Nat.not_lt_of_ge bound) many
  · exact rules.separated _ _ (two u hu) (two v hv) (real.holds u v edge)
  · have upper := rules.near _ _ (two u hu) (real.holds u v edge)
    have lower := high.trans (Diagram.known_degree_le G real v)
    omega

theorem contradiction_of_dead (active : Finset (Fin d.size))
    (covers : ∀ u ∈ active, ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w)
    (k : Nat) (dead : Dead d active (inferred d active k)) : False :=
  dead_of_real_impossible real rules active covers _ (inferred_two real rules active covers k) dead
end

theorem spanning_excluded (order : Nat) (board : PackedBoard) (spans : 21 ≤ board.size)
    (k : Nat) (dead : Dead board.diagram Finset.univ (inferred board.diagram Finset.univ k)) :
    Excluded order board := by
  intro V _ G _ a b rules _ live
  obtain ⟨real⟩ := live
  have size : Fintype.card V ≤ board.size := rules.cap.trans spans
  have full : (Finset.univ : Finset (Fin board.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  refine contradiction_of_dead real rules Finset.univ ?_ k dead
  intro _ _ w _
  have mem : w ∈ (Finset.univ : Finset (Fin board.size)).map real.name := by
    rw [full]
    exact Finset.mem_univ w
  obtain ⟨j,_,same⟩ := Finset.mem_map.mp mem
  exact ⟨j,same⟩

theorem spanning_named_excluded (order : Nat) (board : PackedBoard) (spans : 21 ≤ board.size)
    (vertices : List (Fin board.size))
    (dead : Dead board.diagram Finset.univ (namedBounds board.diagram Finset.univ vertices)) :
    Excluded order board := by
  intro V _ G _ a b rules _ live
  obtain ⟨real⟩ := live
  have size : Fintype.card V ≤ board.size := rules.cap.trans spans
  have full : (Finset.univ : Finset (Fin board.size)).map real.name = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa only [Finset.card_univ, Finset.card_map, Fintype.card_fin] using size
  have covers : ∀ u ∈ (Finset.univ : Finset (Fin board.size)), ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by
    intro _ _ w _
    have mem : w ∈ (Finset.univ : Finset (Fin board.size)).map real.name := by
      rw [full]
      exact Finset.mem_univ w
    obtain ⟨j,_,same⟩ := Finset.mem_map.mp mem
    exact ⟨j,same⟩
  exact dead_of_real_impossible real rules Finset.univ covers _ (named_two real rules _ covers vertices) dead

end W402.LongestPath.Fixed.LocalCertificate.Capacity
