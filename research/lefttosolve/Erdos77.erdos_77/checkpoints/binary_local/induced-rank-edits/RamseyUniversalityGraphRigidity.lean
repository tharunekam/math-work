import RamseyUniversalityFieldRank

namespace Erdos77Universality

/-- An unordered off-diagonal pair is an error if either oriented scalar
entry differs from the corresponding 0/1 graph entry. -/
def discrepancyGraph {V K : Type} [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix V V K) : SimpleGraph V where
  Adj x y := x≠y ∧ (M x y ≠ (if G.Adj x y then 1 else 0) ∨
    M y x ≠ (if G.Adj y x then 1 else 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def discrepancyCount {V K : Type} [Fintype V] [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V K) : Nat := by
  classical
  exact (discrepancyGraph G M).edgeFinset.card

/-- Every approximation to an actual graph avoiding a (k+1)-clique in
both colors obeys the finite edit bound over every field. -/
theorem cliqueFree_matrix_rigidity {V K : Type} [Fintype V] [Nonempty V] [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V K)
    (k C d t : Nat) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (tp : 0<t) (cp : 0<C) (slack : k+1≤C) (width : 2*t≤C) (gap : k*k<2^d)
    (low : M.rank<t) :
    (Fintype.card V)^2 ≤ (((2*t)*C^(2*t))^d-1)*(2*discrepancyCount G M+Fintype.card V) := by
  classical
  let R := fun x y => decide (G.Adj x y)
  have sym (x y) : R x y = R y x := decide_eq_decide.mpr (G.adj_comm x y)
  have cap (S : List V) (c : Bool) (L : List V) (mono : Mono R c S L) : L.length≤k := by
    by_contra! big
    have color {x y : V} (hx : x∈L) (hy : y∈L) (ne : x≠y) :=
      mono_all_edges sym mono hx hy ne
    have card := List.toFinset_card_of_nodup mono.distinct
    cases c with
    | false =>
      apply (SimpleGraph.CliqueFree.mono (Nat.succ_le_of_lt big) blue) L.toFinset
      refine ⟨?_,card⟩
      intro x hx y hy ne
      exact ⟨ne,of_decide_eq_false (color (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) ne)⟩
    | true =>
      apply (SimpleGraph.CliqueFree.mono (Nat.succ_le_of_lt big) red) L.toFinset
      refine ⟨?_,card⟩
      intro x hx y hy ne
      exact of_decide_eq_true (color (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) ne)
  let D := discrepancyGraph G M
  have agree (x y : V) (ne : x≠y) (clean : ¬D.Adj x y) :
      M x y = if R x y then 1 else 0 := by
    have eq : M x y = (if G.Adj x y then 1 else 0) :=
      Classical.byContradiction (fun bad => clean ⟨ne,Or.inl bad⟩)
    simpa only [R,decide_eq_true_eq] using eq
  simpa only [D,discrepancyCount] using
    error_graph_density R M D k C d t tp cp slack width gap low cap agree

end Erdos77Universality

#print axioms Erdos77Universality.cliqueFree_matrix_rigidity
