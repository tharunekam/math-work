import RamseyWidthFinset
import RamseyBounds

namespace Erdos77Modular

private def quotientGraph {n : ℕ} (H : Fin n→Fin n→Bool) (sym : ∀i j,H i j=H j i) :
    SimpleGraph (Fin n) where
  Adj i j:=i≠j ∧ H i j=true
  symm:=⟨fun i j h => ⟨h.1.symm,(sym j i).trans h.2⟩⟩
  loopless:=⟨fun _ h => h.1 rfl⟩

/-- Every substantial child at level j has more than 1/j of the
parent's product of the two clique caps. These children form an actual
(j,j)-avoider in the quotient, at all integer levels j>0. -/
theorem weight_quantile {n : ℕ} (B : Fin n→Block) (H : Fin n→Fin n→Bool)
    (sym : ∀i j,H i j=H j i) (j : ℕ) (positive : 0<j) :
    (Finset.univ.filter (fun i => cliqueWeight (join n B H)<j*cliqueWeight (B i))).card<
      SimpleGraph.diagonalRamsey j := by
  classical
  let W:=cliqueWeight (join n B H)
  let T : Finset (Fin n):=Finset.univ.filter (fun i => W<j*cliqueWeight (B i))
  let G:=quotientGraph H sym
  have impossible (S : Finset (Fin n)) (sub : S⊆T) (card : S.card=j) (c : Bool)
      (mono : ∀i∈S,∀u∈S,i≠u → H i u=c) : False := by
    have cap:=weighted_clique_budget B H c S mono
    have live:S.Nonempty:=Finset.card_pos.mp (by omega)
    have high (i) (hi:i∈S) : W<j*cliqueWeight (B i) := (Finset.mem_filter.mp (sub hi)).2
    have strict:(∑_i∈S,W)<∑i∈S,j*cliqueWeight (B i) := Finset.sum_lt_sum_of_nonempty live high
    rw [Finset.sum_const,nsmul_eq_mul,card,←Finset.mul_sum] at strict
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left j cap)) strict
  by_contra! large
  have card:SimpleGraph.classicalRamsey j j≤T.card:=large
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G j j T card with
    ⟨S,sub,hit⟩|⟨S,sub,hit⟩
  · apply impossible S sub hit.card_eq true
    intro i hi u hu ne
    exact (hit.isClique hi hu ne).2
  · apply impossible S sub hit.card_eq false
    intro i hi u hu ne
    have off : ¬G.Adj i u := (hit.isClique hi hu ne).2
    cases h:H i u with
    | false => rfl
    | true => exact (off ⟨ne,h⟩).elim

/-- A uniform explicit tail estimate for weighting a substitution
quotient, with no dependence on the order of the quotient. -/
theorem weight_quantile_four_pow {n : ℕ} (B : Fin n→Block) (H : Fin n→Fin n→Bool)
    (sym : ∀i j,H i j=H j i) (j : ℕ) (positive : 0<j) :
    (Finset.univ.filter (fun i => cliqueWeight (join n B H)<j*cliqueWeight (B i))).card<4^j :=
  (weight_quantile B H sym j positive).trans_le (Erdos77Bounds.diagonalRamsey_le_four_pow j)

end Erdos77Modular

#print axioms Erdos77Modular.weight_quantile
#print axioms Erdos77Modular.weight_quantile_four_pow
