import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

namespace Erdos77SpencerExact

/-- Number of k-sets with at least two points in a fixed k-set, including itself. -/
def closed (n k : ℕ) : ℕ :=
  n.choose k - ((n-k).choose k + k*(n-k).choose (k-1))

theorem intersection_count {n k j : ℕ} (S : Finset (Fin n)) (hs : S.card=k) (hj : j≤k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun T=>(T∩S).card=j)).card=k.choose j*(n-k).choose (k-j) :=by
  classical
  let U : Finset (Fin n):=Finset.univ
  let P:=U.powersetCard k
  let F:=P.filter (fun T=>(T∩S).card=j)
  let A:=S.powersetCard j
  let B:=(U\S).powersetCard (k-j)
  have split (X : Finset (Fin n)) : (X∩S)∪(X\S)=X :=by
    ext v
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have c : F.card=(A×ˢB).card :=by
    apply Finset.card_nbij' (fun T=>(T∩S,T\S)) (fun p=>p.1∪p.2)
    · intro T hT
      obtain ⟨hP,hj'⟩:=Finset.mem_filter.1 (show T∈F from hT)
      have ht:=(Finset.mem_powersetCard.1 hP).2
      apply Finset.mem_product.2
      refine ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right,hj'⟩,
        Finset.mem_powersetCard.2 ⟨?_,?_⟩⟩
      · intro v hv
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,(Finset.mem_sdiff.1 hv).2⟩
      · rw [Finset.card_sdiff,ht,hj']
    · intro p hp
      obtain ⟨hA,hB⟩:=Finset.mem_product.1 (show p∈A×ˢB from hp)
      obtain ⟨ha,ca⟩:=Finset.mem_powersetCard.1 hA
      obtain ⟨hb,cb⟩:=Finset.mem_powersetCard.1 hB
      have disj : Disjoint p.1 p.2 :=Finset.disjoint_left.2 (by
        intro v av bv
        exact (Finset.mem_sdiff.1 (hb bv)).2 (ha av))
      have eq : (p.1∪p.2)∩S=p.1 :=by
        ext v
        simp only [Finset.mem_inter,Finset.mem_union]
        constructor
        · rintro ⟨av|bv,sv⟩
          · exact av
          · exact ((Finset.mem_sdiff.1 (hb bv)).2 sv).elim
        · exact fun av=>⟨Or.inl av,ha av⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,?_⟩,?_⟩
      · rw [Finset.card_union_of_disjoint disj,ca,cb]
        omega
      · rw [eq,ca]
    · intro T _
      exact split T
    · intro p hp
      obtain ⟨hA,hB⟩:=Finset.mem_product.1 (show p∈A×ˢB from hp)
      have ha:=(Finset.mem_powersetCard.1 hA).1
      have hb:=(Finset.mem_powersetCard.1 hB).1
      apply Prod.ext
      · ext v
        change v∈(p.1∪p.2)∩S↔_
        simp only [Finset.mem_inter,Finset.mem_union]
        constructor
        · rintro ⟨av|bv,sv⟩
          · exact av
          · exact ((Finset.mem_sdiff.1 (hb bv)).2 sv).elim
        · exact fun av=>⟨Or.inl av,ha av⟩
      · ext v
        change v∈(p.1∪p.2)\S↔_
        simp only [Finset.mem_sdiff,Finset.mem_union]
        constructor
        · rintro ⟨av|bv,sv⟩
          · exact (sv (ha av)).elim
          · exact bv
        · exact fun bv=>⟨Or.inr bv,(Finset.mem_sdiff.1 (hb bv)).2⟩
  change F.card=_
  rw [c]
  simp [A,B,U,Finset.card_sdiff_of_subset (Finset.subset_univ S),hs]

theorem closed_count {n k : ℕ} (S : Finset (Fin n)) (hs : S.card=k) (hk : 2≤k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun T=>2≤(T∩S).card)).card=closed n k :=by
  classical
  let P:=(Finset.univ : Finset (Fin n)).powersetCard k
  let p:=fun T : Finset (Fin n)=>(T∩S).card
  have z : (P.filter (fun T=>p T=0)).card=(n-k).choose k :=by
    simpa [P,p] using intersection_count (j:=0) S hs (by omega)
  have o : (P.filter (fun T=>p T=1)).card=k*(n-k).choose (k-1) :=by
    simpa [P,p] using intersection_count (j:=1) S hs (by omega)
  have h0:=Finset.card_filter_add_card_filter_not (s:=P) (fun T=>p T=0)
  let Q:=P.filter (fun T=>¬p T=0)
  have h1:=Finset.card_filter_add_card_filter_not (s:=Q) (fun T=>p T=1)
  have c1 : Q.filter (fun T=>p T=1)=P.filter (fun T=>p T=1) :=by
    ext T
    simp only [Q,Finset.mem_filter]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · rintro ⟨hT,hp⟩
      exact ⟨⟨hT,by omega⟩,hp⟩
  have c2 : Q.filter (fun T=>¬p T=1)=P.filter (fun T=>2≤p T) :=by
    ext T
    simp only [Q,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hT,hz⟩,ho⟩
      exact ⟨hT,by omega⟩
    · rintro ⟨hT,hp⟩
      exact ⟨⟨hT,by omega⟩,by omega⟩
  rw [c1,c2,o] at h1
  change (P.filter (fun T=>p T=0)).card+Q.card=P.card at h0
  rw [z] at h0
  have tot : P.card=n.choose k :=by simp [P]
  change (P.filter (fun T=>2≤p T)).card=_
  unfold closed
  omega


/-- Multiplying by k! gives an integer test evaluable in O(k)
multiplications, even for n much larger than machine integers. -/
def scaled (n k : ℕ) : ℕ :=
  n.descFactorial k-((n-k).descFactorial k+(k*k)*(n-k).descFactorial (k-1))

theorem scaled_eq (n k : ℕ) (hk : 0<k) : scaled n k=k.factorial*closed n k :=by
  have fact : k.factorial=k*(k-1).factorial :=by
    cases k with
    | zero=>omega
    | succ t=>simp [Nat.factorial_succ]
  have term : (k*k)*(n-k).descFactorial (k-1)=k.factorial*(k*(n-k).choose (k-1)) :=by
    rw [Nat.descFactorial_eq_factorial_mul_choose,fact]
    ring
  simp only [scaled,closed,Nat.mul_sub_left_distrib,Nat.mul_add,←term,
    Nat.descFactorial_eq_factorial_mul_choose]

theorem integer_of_scaled {n k : ℕ} (hk : 0<k)
    (h : 6*scaled n k≤k.factorial*2^(k.choose 2)) :
    6*closed n k≤2^(k.choose 2) :=by
  apply (fun h=>Nat.le_of_mul_le_mul_left h (Nat.factorial_pos k))
  calc
    k.factorial*(6*closed n k)=6*scaled n k :=by rw [scaled_eq n k hk];ring
    _ ≤ _ :=h

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.intersection_count
#print axioms Erdos77SpencerExact.closed_count
#print axioms Erdos77SpencerExact.scaled_eq
#print axioms Erdos77SpencerExact.integer_of_scaled
