import FiveOddChart
import FiveRegisteredOrderUnits
import FiveGenericSmoothCharts

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The five new integral branch labels are 0,4,2,3,1 in order. -/
theorem odd_branch_reduction {R:Type*} [CommRing R] (red:R→+*ZMod 5)
    (lambda:R) (A:Rˣ) (V:Fin 4→Rˣ) (hλ:red lambda=0) (hA:red (A:R)=1)
    (hV:∀j,red (V j:R)=(j.succ.val:ZMod 5)) :
    red (oddScale A V:R)= -1 ∧
    (∀j:Fin 5,red (oddRoots lambda A V j)=(show ZMod 5 from Equiv.swap (1:Fin 5) 4 j)) ∧
    (oddBranch lambda A V).map red=X^5-X := by
  have valL : (oddScale A V:R)=(A:R)*∏j:Fin 4,-(V j:R) := by simp [oddScale]
  have scale : red (oddScale A V:R)= -1 := by
    rw [valL,map_mul,hA,one_mul,map_prod]
    simp only [map_neg,hV]
    decide
  have entry (j:Fin 4) : red (↑(V j)⁻¹:R)=((j.succ.val:ZMod 5))⁻¹ := by
    have h := congrArg red (Units.val_inv (V j))
    simp only [map_mul,map_one,hV] at h
    exact (show ∀u v:ZMod 5,u*v=1→v=u⁻¹ by decide) _ _ h
  have labels (j:Fin 5) : red (oddRoots lambda A V j)=(show ZMod 5 from Equiv.swap (1:Fin 5) 4 j) := by
    fin_cases j <;> simp only [oddRoots,map_mul,scale,reciprocalRoots,Fin.cases_zero,
      Fin.cases_succ,map_neg,hλ,neg_zero,zero_mul,entry] <;> decide
  refine ⟨scale,labels,?_⟩
  simp only [oddBranch,map_prod,Polynomial.map_sub,map_X,map_C,labels]
  calc (∏j:Fin 5,X-C (show ZMod 5 from Equiv.swap (1:Fin 5) 4 j))=
        ∏j:Fin 5,X-C (show ZMod 5 from j) :=
          (Equiv.swap (1:Fin 5) 4).prod_comp (fun j=>X-C (show ZMod 5 from j))
       _=X^5-X := orbit_factor C X

/-- On the registered signed data, one integral monic quintic supplies
the reciprocal chart of the original Frey sextic. Its five branch sections
are pairwise disjoint over the original order. -/
theorem registered_split_odd_model (y k:ℤ) (hc:y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a-1
    let b := betaB a
    let u := constant a (k:ℤ_[5])
    ∃ (r₀:R) (A:Rˣ) (E:Fin 5→R) (V:Fin 4→Rˣ),
      let L:R := oddScale A V
      let P := oddBranch lambda A V
      P.Monic ∧ P.natDegree=5 ∧ P.map (residue a)=X^5-X ∧
      (∀i j:Fin 5,i≠j→IsUnit (oddRoots lambda A V i-oddRoots lambda A V j)) ∧
      (∀x,(sextic u (constant a a)).eval (r₀+lambda*b*x)=lambda^5*b^6*(affineBranch (A:R) lambda E).eval x) ∧
      (∀t,P.eval (L*t)=L^4*(infinityBranch (A:R) lambda E).eval t) := by
  let a := -12*(y:ℤ_[5])
  let R := BinaryRing a
  haveI : IsDomain R := registered_integral_domain y hc
  let lambda := zetaB a-1
  let b := betaB a
  have ha : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨s,r,D,fac,hs,hr,_,hD,he,_,_⟩ := registered_full_sextic y k hc
  obtain ⟨bi,hbi⟩ := inverse_beta a ha
  let AA := (r 0-constant a s)*bi
  let E := fun j=>D j*bi
  have ri := congrArg (residue a) hbi
  simp only [map_mul,map_one] at ri
  have hA : residue a AA=1 := by rw [AA,map_mul,map_sub,hr,hs,sub_zero,ri]
  have hE (j:Fin 5) : residue a (E j)=(j.val:ZMod 5) := by
    rw [E,map_mul,he]
    calc _=(residue a b*residue a bi)*(j.val:ZMod 5) := by ring
         _=_ := by rw [ri,one_mul]
  have h0 : E 0=0 := by
    have zz := hD 0
    rw [sub_self] at zz
    have hDz := (mul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr (registered_zeta_ne_one y hc))
    simp [E,hDz]
  obtain ⟨A,hAu⟩ := registered_unit_of_residue y hc AA (hA.trans_ne one_ne_zero)
  have eu (j:Fin 4) : IsUnit (E j.succ) := registered_unit_of_residue y hc _ (by
    rw [hE]; fin_cases j <;> decide)
  choose V hV using eu
  have Vred (j:Fin 4) : residue a (V j:R)=(j.succ.val:ZMod 5) := by rw [hV,hE]
  obtain ⟨_,labels,redP⟩ := odd_branch_reduction (residue a) lambda A V (by simp [lambda])
    (hAu ▸ hA) Vred
  refine ⟨r 0,A,E,V,oddBranch_monic _ _ _,oddBranch_degree _ _ _,redP,?_,?_,?_⟩
  · intro i j hij
    apply registered_unit_of_residue y hc
    rw [map_sub,labels,labels,sub_ne_zero]
    exact (Equiv.swap (1:Fin 5) 4).injective.ne hij
  · rw [hAu]
    exact normalized_branch_evaluation _ _ _ _ _ _ _ r D hbi hD fac
  · exact odd_chart_evaluation lambda A E V h0 (fun j=>(hV j).symm)

#print axioms odd_branch_reduction
#print axioms registered_split_odd_model
end
end BealCM.FiveFibre.IntegralTower
