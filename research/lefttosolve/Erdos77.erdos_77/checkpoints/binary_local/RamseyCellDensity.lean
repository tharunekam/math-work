import Support
import Mathlib.Data.Finset.Powerset

namespace Erdos77CellRules

open Finset Erdos77Deletion

/-- Any family of t-subsets hitting every A-subset has density at least
one over choose(A,t) among all t-subsets. All counts are integral. -/
theorem covering_density {V : Type*} [DecidableEq V] (S : Finset V)
    (F : Finset (Finset V)) {t A : ℕ} (ht : t≤A) (hA : A≤S.card)
    (uniform : ∀e∈F,e⊆S ∧ e.card=t)
    (covers : ∀u∈S.powersetCard A,∃e∈F,e⊆u) :
    S.card.choose t≤F.card*A.choose t :=by
  classical
  let U:=S.powersetCard A
  let z:=(S.card-t).choose (A-t)
  have zp : 0<z:=Nat.choose_pos (by omega)
  have single : ∀u∈U,1≤(F.filter (fun e=>e⊆u)).card :=by
    intro u hu
    obtain ⟨e,he,sub⟩:=covers u hu
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,sub⟩⟩
  have each : ∀e∈F,(U.filter (fun u=>e⊆u)).card=z :=by
    intro e he
    rcases uniform e he with ⟨sub,sz⟩
    change ((S.powersetCard A).filter (e⊆·)).card=_
    rw [card_filter_powersetCard_subset e S A sub (sz.trans_le ht),sz]
  have double : S.card.choose A≤F.card*z :=by
    calc
      S.card.choose A = ∑_u∈U,1 :=by simp [U]
      _ ≤ ∑u∈U,(F.filter (fun e=>e⊆u)).card :=sum_le_sum single
      _ = ∑e∈F,(U.filter (fun u=>e⊆u)).card :=
        Erdos77Moments.sum_card_filter_swap U F (fun u e=>e⊆u)
      _ = ∑_e∈F,z :=sum_congr rfl each
      _ = F.card*z :=by simp
  have bound:=Nat.mul_le_mul_right (A.choose t) double
  rw [Nat.choose_mul ht] at bound
  change S.card.choose t*z≤F.card*z*A.choose t at bound
  rw [Nat.mul_right_comm F.card z (A.choose t)] at bound
  by_contra! bad
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right bad zp)

/-- The c-cliques in an actual opposite-k-clique-free Ramsey graph
hit every off-diagonal-threshold subset of every sufficiently large fiber. -/
theorem clique_density {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {t k A : ℕ} (ht : t≤A) (hA : A≤S.card)
    (threshold : SimpleGraph.classicalRamsey t k≤A) (other : Gᶜ.CliqueFree k) :
    S.card.choose t≤(cliquesIn G S t).card*A.choose t :=by
  classical
  apply covering_density S (cliquesIn G S t) ht hA
  · intro e he
    have hit:=(mem_cliquesIn G S e t).mp he
    exact ⟨hit.1,hit.2.card_eq⟩
  · intro u hu
    have uinfo:=mem_powersetCard.mp hu
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G t k u
      (threshold.trans_eq uinfo.2.symm) with ⟨e,sub,hit⟩|⟨e,_,hit⟩
    · exact ⟨e,(mem_cliquesIn G S e t).2 ⟨sub.trans uinfo.1,hit⟩,sub⟩
    · exact (other e hit).elim

/-- For arbitrary neighborhoods of the columns, a row t-clique has at least
B common columns once the two integral sides cross strictly. -/
theorem clique_with_many_columns {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (S : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t k A L B : ℕ} (ht : t≤A) (hA : A≤L)
    (threshold : SimpleGraph.classicalRamsey t k≤A) (other : Gᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆S) (large : ∀w∈Y,L≤(nbr w).card)
    (mass : (B-1)*(S.card.choose t)*(A.choose t)<Y.card*L.choose t) :
    ∃e⊆S,G.IsNClique t e ∧ B≤(Y.filter (fun w=>e⊆nbr w)).card :=by
  classical
  let F:=cliquesIn G S t
  have localcount (w : W) (hw : w∈Y) :
      L.choose t≤((F.filter (fun e=>e⊆nbr w)).card)*(A.choose t) :=by
    have eqn : F.filter (fun e=>e⊆nbr w)=cliquesIn G (nbr w) t :=by
      ext e
      simp only [F,mem_filter,mem_cliquesIn]
      constructor
      · rintro ⟨⟨_,hit⟩,sub⟩
        exact ⟨sub,hit⟩
      · rintro ⟨sub,hit⟩
        exact ⟨⟨sub.trans (inside w hw),hit⟩,sub⟩
    rw [eqn]
    exact (Nat.choose_le_choose t (large w hw)).trans
      (clique_density G (nbr w) ht (hA.trans (large w hw)) threshold other)
  by_contra none
  have caps (e : Finset V) (he : e∈F) : (Y.filter (fun w=>e⊆nbr w)).card≤B-1 :=by
    have info:=(mem_cliquesIn G S e t).mp he
    by_contra! bad
    exact none ⟨e,info.1,info.2,by omega⟩
  have sizeF : F.card≤S.card.choose t :=by
    rw [←card_powersetCard t S]
    apply card_le_card
    intro e he
    have z:=(mem_cliquesIn G S e t).mp he
    exact mem_powersetCard.mpr ⟨z.1,z.2.card_eq⟩
  have total : (∑w∈Y,(F.filter (fun e=>e⊆nbr w)).card)≤(B-1)*(S.card.choose t) :=by
    rw [Erdos77Moments.sum_card_filter_swap Y F (fun w e=>e⊆nbr w)]
    calc
      _ ≤ ∑_e∈F,(B-1) :=sum_le_sum caps
      _ = (B-1)*F.card :=by simp [Nat.mul_comm]
      _ ≤ (B-1)*(S.card.choose t) :=Nat.mul_le_mul_left _ sizeF
  have lower : Y.card*L.choose t≤(∑w∈Y,(F.filter (fun e=>e⊆nbr w)).card)*(A.choose t) :=by
    rw [sum_mul]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum localcount
  exact (Nat.not_lt_of_ge (lower.trans (Nat.mul_le_mul_right _ total))) mass

end Erdos77CellRules

#print axioms Erdos77CellRules.covering_density
#print axioms Erdos77CellRules.clique_density
#print axioms Erdos77CellRules.clique_with_many_columns
