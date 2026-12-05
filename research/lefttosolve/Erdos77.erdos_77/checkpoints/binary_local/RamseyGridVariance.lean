import RamseyGridSecondMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Grid

open Finset

noncomputable def excess (N M t : ℕ) : ℕ := by
  classical
  exact ∑P : Transversal N M t,∑Q : Transversal N M t,
    (2^((sites P)∩(sites Q)).card.choose 2-1)

private theorem pair_normalization {N M t : ℕ} (P Q : Transversal N M t) :
    (2^(t.choose 2))^2 *
      2^((freshEdges N M).card-(t.choose 2+t.choose 2-((sites P)∩(sites Q)).card.choose 2)) =
      2^(freshEdges N M).card * 2^((sites P)∩(sites Q)).card.choose 2 := by
  let D:=(freshEdges N M).card
  let c:=t.choose 2
  let j:=((sites P)∩(sites Q)).card.choose 2
  have sub:=union_subset (transversal_free (sites_separated P)) (transversal_free (sites_separated Q))
  have le:=card_le_card sub
  have elems:=card_union_add_card_inter ((sites P).powersetCard 2) ((sites Q).powersetCard 2)
  have inter : ((sites P).powersetCard 2)∩((sites Q).powersetCard 2)=((sites P)∩(sites Q)).powersetCard 2 := by
    ext e;simp only [mem_inter,mem_powersetCard,subset_inter_iff];tauto
  rw [inter,card_powersetCard,card_powersetCard,card_powersetCard,sites_card,sites_card] at elems
  change (2^c)^2*2^(D-(c+c-j))=2^D*2^j
  rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  congr 1
  dsimp only [c,D,j]
  omega

private theorem count_transversals (N M t : ℕ) :
    Fintype.card (Transversal N M t)=N.descFactorial t*M.descFactorial t := by
  simp only [Transversal,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin]

/-- A zero-hit certificate in integer form. Its right side contains
only overlapping pairs sharing at least two cells. -/
theorem missed_completions (N M t : ℕ) :
    ((freshEdges N M).powerset.filter (fun A=>hits N M t A=0)).card*
      (N.descFactorial t*M.descFactorial t)^2≤2^(freshEdges N M).card*excess N M t := by
  classical
  let D:=(freshEdges N M).card
  let c:=t.choose 2
  let J:=jointTotal N M t
  let T:=N.descFactorial t*M.descFactorial t
  let z:=2^D
  let v:=2^c
  let Ω:=(freshEdges N M).powerset
  let covered:=(Ω.filter (fun A=>0<hits N M t A)).card
  let missed:=(Ω.filter (fun A=>hits N M t A=0)).card
  let E:=excess N M t
  change missed*T^2≤z*E
  by_cases live : Nonempty (Transversal N M t)
  · obtain ⟨P⟩:=live
    have bits:c≤D := by
      have h:=card_le_card (transversal_free (sites_separated P))
      simpa only [card_powersetCard,sites_card] using h
    have adjust:v*2^(D-c)=z := by change 2^c*2^(D-c)=2^D;rw [←Nat.pow_add,show c+(D-c)=D by omega]
    have norm : v^2*J=z*(T^2+E) := by
      change (2^c)^2*(∑P : Transversal N M t,∑Q : Transversal N M t,
        2^(D-(c+c-((sites P)∩(sites Q)).card.choose 2)))=_
      simp only [mul_sum]
      calc
        _ = ∑P : Transversal N M t,∑Q : Transversal N M t,
              z*(1+(2^((sites P)∩(sites Q)).card.choose 2-1)) := by
          apply sum_congr rfl;intro P _
          apply sum_congr rfl;intro Q _
          have h:=pair_normalization P Q
          have pos:=Nat.two_pow_pos (((sites P)∩(sites Q)).card.choose 2)
          rw [show 1+(2^((sites P)∩(sites Q)).card.choose 2-1)=2^((sites P)∩(sites Q)).card.choose 2 by omega]
          exact h
        _ = z*(T^2+E) := by
          dsimp only [E,excess,T]
          simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,count_transversals,Nat.pow_two]
    have cov: (T*2^(D-c))^2≤covered*J := covered_completions N M t
    have zn : 0<z:=Nat.two_pow_pos D
    have main : z*T^2≤covered*(T^2+E) := by
      apply Nat.le_of_mul_le_mul_left (c:=z) _ zn
      calc
        z*(z*T^2)=(v*(T*2^(D-c)))^2 := by rw [show v*(T*2^(D-c))=T*z by rw [←adjust];ring];ring
        _ = v^2*(T*2^(D-c))^2 := Nat.mul_pow _ _ _
        _ ≤ v^2*(covered*J) := Nat.mul_le_mul_left _ cov
        _ = covered*(v^2*J) := by ring
        _ = z*(covered*(T^2+E)) := by rw [norm];ring
    have sum : covered+missed=z := by
      have h:=card_filter_add_card_filter_not (s:=Ω) (fun A=>0<hits N M t A)
      simpa only [Nat.not_lt,Nat.le_zero,card_powerset] using h
    have le : covered≤z:=by omega
    have error:=Nat.mul_le_mul_right E le
    rw [←sum,Nat.add_mul] at main
    nlinarith only [main,error]
  · letI : IsEmpty (Transversal N M t):=not_nonempty_iff.mp live
    have empty:T=0 := (count_transversals N M t).symm.trans (Fintype.card_eq_zero)
    simp [empty]

end Erdos77Grid

#print axioms Erdos77Grid.missed_completions
