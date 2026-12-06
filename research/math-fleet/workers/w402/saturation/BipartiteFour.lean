import MarkedSaturation

namespace W402.MarkedSaturation

open SimpleGraph

variable {V : Type}

private theorem even_walk_iff_same_color {G : SimpleGraph V} (color : V → Bool)
    (proper : ∀ {a b : V}, G.Adj a b → color a ≠ color b) {a b : V} (p : G.Walk a b) :
    p.length % 2 = 0 ↔ color a = color b := by
  induction p with
  | nil => simp
  | @cons x y z xy tail ih =>
    have different := proper xy
    rw [Walk.length_cons]
    cases cx : color x <;> cases cy : color y <;> cases cz : color z <;>
      simp_all <;> omega

variable [Fintype V]

/-- A bound for two possible degree-two vertices implies the corresponding bipartite
bound for four. Joining two marks of one color creates no new even cycle. -/
theorem bipartite_four_of_two
    (two : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V), D.card ≤ 2 →
      (∀ v, 2 ≤ H.degree v) → (∀ v ∉ D, 3 ≤ H.degree v) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H)
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Bool)
    (proper : ∀ {a b : V}, G.Adj a b → color a ≠ color b) (M : Finset V)
    (small : M.card ≤ 4) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases few : M.card ≤ 2
  · exact two G M few floor ordinary
  have many : (Finset.univ : Finset Bool).card < M.card := by
    simpa using (by omega : 2 < M.card)
  obtain ⟨a, ha, b, hb, distinct, same⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := color) many (fun _ _ => Finset.mem_univ _)
  let H := G ⊔ fromEdgeSet {s(a,b)}
  have sub : G ≤ H := le_sup_left
  have missing : ¬G.Adj a b := fun old => proper old same
  have fresh : H.Adj a b := Or.inr ⟨rfl, distinct⟩
  have increase {u v : V} (absent : ¬G.Adj u v) (newEdge : H.Adj u v) : G.degree u < H.degree u := by
    apply Finset.card_lt_card
    apply lt_of_le_not_ge
    · intro w old
      exact (H.mem_neighborFinset u w).mpr (sub ((G.mem_neighborFinset u w).mp old))
    · intro back
      exact absent ((G.mem_neighborFinset u v).mp (back ((H.mem_neighborFinset u v).mpr newEdge)))
  let D := (M.erase a).erase b
  have hb' : b ∈ M.erase a := Finset.mem_erase.mpr ⟨distinct.symm, hb⟩
  have count : D.card ≤ 2 := by
    dsimp only [D]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  have floorH (v : V) := (floor v).trans (degree_le_of_le sub)
  have ordinaryH (v : V) (outside : v ∉ D) : 3 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      have h := increase missing fresh
      have base := floor a
      omega
    by_cases vb : v = b
    · subst v
      have h := increase (fun old => missing old.symm) fresh.symm
      have base := floor b
      omega
    apply (ordinary v ?_).trans (degree_le_of_le sub)
    intro member
    exact outside (Finset.mem_erase.mpr ⟨vb, Finset.mem_erase.mpr ⟨va, member⟩⟩)
  obtain ⟨k, hk, cycle⟩ := two H D count floorH ordinaryH
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have power : 2^(2+t) = 4*(2^t) := by norm_num [pow_add]
  have positive : 0 < 2^t := pow_pos (by decide : 0 < (2 : ℕ)) t
  have old (e : Sym2 V) (member : e ∈ H.edgeSet) (other : e ≠ s(a,b)) : e ∈ G.edgeSet := by
    change e ∈ (G ⊔ fromEdgeSet {s(a,b)}).edgeSet at member
    rw [edgeSet_sup] at member
    rcases member with prior | added
    · exact prior
    · rw [edgeSet_fromEdgeSet] at added
      exact (other added.1).elim
  refine ⟨2+t, by omega, ?_⟩
  rcases cycle_or_path_of_one_new_edge (by omega : 2 < 2^(2+t)) old cycle with retained | joined
  · exact retained
  · obtain ⟨p, _, length⟩ := joined
    have even := (even_walk_iff_same_color color proper p).mpr same
    omega

#print axioms bipartite_four_of_two

end W402.MarkedSaturation
