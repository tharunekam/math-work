module
public import RamseySpencerChoose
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

/-- Spencer's 1977 local-lemma bound, with an explicit even-order cutoff.
The candidate order is exactly where ordinary first-moment alteration fails. -/
theorem even_diagonal_above_alteration_boundary (t : ℕ) (large : 123≤t) :
    (2*t+2)*2^t < SimpleGraph.diagonalRamsey (2*t+2) := by
  let k := 2*t+2
  let n := k*2^t
  let E := k.choose 2
  let c := n.choose (k-2)
  have h := Erdos77RamseyEntropy.spencer_binomial_budget t large
  have sub : k-2=2*t := by dsimp [k]; omega
  have numeric : 3*(2*(E*c)+2)≤2^E := by
    change 3*(2*(k.choose 2 * (n.choose (k-2)))+2)≤2^(k.choose 2)
    rw [sub]
    dsimp only [n,k]
    omega
  have real_bound : (3:ℝ)*(2*((E*c : ℕ):ℝ)+2)≤2^E := by exact_mod_cast numeric
  have positive : (0:ℝ)≤2*((E*c : ℕ):ℝ)+2 := by positivity
  have admissible : Real.exp 1*(2*((E*c : ℕ):ℝ)+2)≤2^E :=
    (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le positive).trans real_bound
  have prior := ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma n k (by dsimp [k]; omega) admissible
  exact prior.trans_le (donor_le_diagonal k)

end Erdos77Spencer

#print axioms ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma
#print axioms Erdos77Spencer.donor_le_diagonal
#print axioms Erdos77Spencer.even_diagonal_above_alteration_boundary
