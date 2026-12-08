import MixedPowerDifferences

/-! Polarization on the actual vertices of a finite prime-field cube.
The single polynomial assigned to each vertex depends only on the original
multiaffine coefficients. It is independent of the basepoint and all
physical increments, including their signs and coincidences. -/

namespace OMA.PhysicalPolarization
open Finset Polynomial
open scoped BigOperators
open OMA.MixedPowerDifferences

variable {ι K:Type*} [DecidableEq ι] [Field K]

noncomputable def cube (T:Finset ι) (h:ι→K) (f:K→K) (a:K) : K :=
  ∑ U∈T.powerset,(-1:K)^(T.card-U.card)*f (a+∑ i∈U,h i)

private theorem cube_insert (T:Finset ι) {i:ι} (hi:i∉T) (h:ι→K) (f:K→K) (a:K) :
    cube (insert i T) h f a=cube T h (shiftDiff (h i) f) a := by
  classical
  unfold cube
  rw [sum_powerset_insert hi,←sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have sub:=mem_powerset.mp hU
  have hu:i∉U:=fun e=>hi (sub e)
  have le:=card_le_card sub
  rw [card_insert_of_notMem hi,card_insert_of_notMem hu,sum_insert hu,
    show T.card+1-U.card=(T.card-U.card)+1 by omega,
    show T.card+1-(U.card+1)=T.card-U.card by omega,pow_succ]
  change _=(-1:K)^(T.card-U.card)*(f ((a+∑ j∈U,h j)+h i)-f (a+∑ j∈U,h j))
  rw [show a+(h i+∑ j∈U,h j)=(a+∑ j∈U,h j)+h i by abel]
  ring

private theorem list_realization (T:Finset ι) (h:ι→K) :
    ∃ ds:List K, ds.length=T.card ∧ ds.prod=(∏i∈T,h i) ∧
      ∀ f a,cube T h f a=differences ds f a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[],rfl,by simp,?_⟩
    intro f a
    simp [cube,differences]
  | @insert i T hi ih =>
    obtain ⟨ds,len,prod,eval⟩:=ih
    refine ⟨h i::ds,?_,?_,?_⟩
    · simp [len,hi]
    · simp [prod,hi]
    · intro f a
      rw [cube_insert T hi]
      exact eval (shiftDiff (h i) f) a

/-- The alternating sum is taken on the original physical vertices, with
one vertex for each subset of directions. -/
theorem genuine_monomial_cube (T:Finset ι) (h:ι→K) (a:K) :
    cube T h (fun x=>x^T.card) a=(T.card.factorial:K)*(∏i∈T,h i) := by
  obtain ⟨ds,len,prod,eval⟩:=list_realization T h
  rw [eval]
  have top:=mixed_power_top ds a
  rwa [len,prod] at top

variable [Fintype ι]

noncomputable def cornerTerm (c:Finset ι→K) (U S:Finset ι) : K[X] :=
  if U⊆S then monomial S.card ((c S/(S.card.factorial:K))*(-1:K)^(S.card-U.card)) else 0

noncomputable def cornerPolynomial (c:Finset ι→K) (U:Finset ι) : K[X] :=
  ∑ S:Finset ι,cornerTerm c U S

theorem corner_degree (c:Finset ι→K) (U:Finset ι) :
    (cornerPolynomial c U).natDegree≤Fintype.card ι := by
  classical
  have term (S:Finset ι) : (cornerTerm c U S).natDegree≤Fintype.card ι := by
    by_cases h:U⊆S
    · rw [cornerTerm,if_pos h]
      exact (natDegree_monomial_le _).trans (card_le_univ S)
    · simp [cornerTerm,h]
  have sums (A:Finset (Finset ι)) : (∑ S∈A,cornerTerm c U S).natDegree≤Fintype.card ι := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert S A hs ih =>
      rw [sum_insert hs]
      exact natDegree_add_le_of_degree_le (term S) ih
  exact sums univ

/-- Every specified multiaffine frequency has one univariate polynomial
at each actual vertex; the identity is simultaneous for all placements of
the cube. The only characteristic hypothesis concerns factorials up to
its dimension. -/
theorem multiaffine_at_physical_vertices (c:Finset ι→K)
    (unit:∀ S:Finset ι,(S.card.factorial:K)≠0) (a:K) (h:ι→K) :
    (∑ S:Finset ι,c S*(∏i∈S,h i))=
      ∑ U:Finset ι,(cornerPolynomial c U).eval (a+∑i∈U,h i) := by
  classical
  let u (U:Finset ι):=a+∑i∈U,h i
  have contribution (S:Finset ι) :
      (∑ U:Finset ι,(cornerTerm c U S).eval (u U))=c S*(∏i∈S,h i) := by
    let t (U:Finset ι):=(-1:K)^(S.card-U.card)*(u U)^S.card
    have pt (U:Finset ι) : (cornerTerm c U S).eval (u U)=
        if U⊆S then (c S/(S.card.factorial:K))*t U else 0 := by
      by_cases sub:U⊆S
      · simp only [cornerTerm,if_pos sub,eval_monomial,t]
        ring
      · simp [cornerTerm,sub]
    simp_rw [pt]
    rw [←sum_filter]
    have same : (univ.filter (fun U:Finset ι=>U⊆S))=S.powerset := by
      ext U
      simp
    rw [same,←mul_sum]
    change (c S/(S.card.factorial:K))*cube S h (fun x=>x^S.card) a = _
    rw [genuine_monomial_cube]
    field_simp [unit S] <;> ring
  have expand (U:Finset ι) :
      (cornerPolynomial c U).eval (u U)=∑ S:Finset ι,(cornerTerm c U S).eval (u U) := by
    simp [cornerPolynomial,eval_finsetSum]
  change _=∑ U:Finset ι,(cornerPolynomial c U).eval (u U)
  simp_rw [expand]
  rw [sum_comm]
  exact (sum_congr rfl (fun S _=>contribution S)).symm

end OMA.PhysicalPolarization
