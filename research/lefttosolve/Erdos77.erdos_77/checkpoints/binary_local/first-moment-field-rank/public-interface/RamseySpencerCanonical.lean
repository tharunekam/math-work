module
public import RamseySpencerExactCriterion
public import ProbMethodCombinatorics.LocalLemma
public import RamseyBounds

public section

namespace Erdos77Spencer

/-- Every actual pinned diagonal Ramsey order satisfies the symmetric-Bool
Ramsey property used by the external formalization of Spencer's theorem. -/
theorem donor_le_diagonal (k : ℕ) :
    ProbMethodCombinatorics.ramseyNumber k ≤ SimpleGraph.diagonalRamsey k := by
  classical
  apply Nat.sInf_le
  intro c sym
  let G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k)) := {
    Adj := fun x y => x≠y ∧ c x y=true
    symm := ⟨fun x y h => ⟨h.1.symm,(sym y x).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  have card : SimpleGraph.classicalRamsey k k ≤ (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k))).card := by
    simpa only [Finset.card_univ,Fintype.card_fin,SimpleGraph.diagonalRamsey] using
      (Nat.le_refl (SimpleGraph.classicalRamsey k k))
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k Finset.univ card with
    ⟨S,_,hit⟩ | ⟨S,_,hit⟩
  · exact ⟨S,hit.card_eq,true,fun x hx y hy ne => (hit.isClique hx hy ne).2⟩
  · refine ⟨S,hit.card_eq,false,?_⟩
    intro x hx y hy ne
    have off : ¬G.Adj x y := (hit.isClique hx hy ne).2
    cases h : c x y with
    | false => rfl
    | true => exact (off ⟨ne,h⟩).elim

/-- Spencer 1977 on the actual pinned diagonal Ramsey definition. -/
theorem scaled_diagonal_spencer (k t : ℕ) (large : 248≤k) (scale : 2*t+2≤k) :
    k*2^t < SimpleGraph.diagonalRamsey k := by
  have cert := (spencer_condition_iff k t large).mpr scale
  have donor := ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma (k*2^t) k (by omega) cert
  exact donor.trans_le (donor_le_diagonal k)

/-- The finite table and the all-order tail give a canonical Ramsey witness
at every admissible dyadic index, including the small nonuniform cases. -/
theorem scaled_diagonal_spencer_exact (k t : ℕ) (hk : 2≤k) (ht : t<Erdos77RamseyEntropy.spencerFirstBad k) :
    k*2^t < SimpleGraph.diagonalRamsey k := by
  have cert := (exact_spencer_criterion k t hk).mpr ht
  exact (ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma (k*2^t) k hk cert).trans_le (donor_le_diagonal k)

end Erdos77Spencer

#print axioms ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma
#print axioms Erdos77Spencer.donor_le_diagonal
#print axioms Erdos77Spencer.scaled_diagonal_spencer

#print axioms Erdos77Spencer.scaled_diagonal_spencer_exact
