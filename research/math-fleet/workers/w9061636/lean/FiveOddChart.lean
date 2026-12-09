import FiveIntegralSmoothCharts
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

variable {R : Type*} [CommRing R]

def oddScale (A:Rˣ) (V:Fin 4→Rˣ) : Rˣ := A*∏j:Fin 4,-V j
def reciprocalRoots (λ:R) (A:Rˣ) (V:Fin 4→Rˣ) : Fin 5→R :=
  Fin.cases (-λ*(↑A⁻¹:R)) (fun j=>(↑(V j)⁻¹:R))
def oddRoots (λ:R) (A:Rˣ) (V:Fin 4→Rˣ) (j:Fin 5) : R :=
  (oddScale A V:R)*reciprocalRoots λ A V j
def oddBranch (λ:R) (A:Rˣ) (V:Fin 4→Rˣ) : R[X] :=
  ∏j:Fin 5,X-C (oddRoots λ A V j)

theorem oddBranch_monic (λ:R) (A:Rˣ) (V:Fin 4→Rˣ) : (oddBranch λ A V).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)

theorem oddBranch_degree [Nontrivial R] (λ:R) (A:Rˣ) (V:Fin 4→Rˣ) :
    (oddBranch λ A V).natDegree=5 := by
  rw [oddBranch,natDegree_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)]
  simp

/-- The zero-labelled branch becomes the unique odd-degree point at infinity.
Every remaining branch point has an integral coordinate, and the leading
coefficient is explicitly a fourth-power-compatible change of scale. -/
theorem odd_chart_evaluation (λ:R) (A:Rˣ) (E:Fin 5→R) (V:Fin 4→Rˣ)
    (hz:E 0=0) (hv:∀j,E j.succ=V j) (t:R) :
    (oddBranch λ A V).eval ((oddScale A V:R)*t)=
      (oddScale A V:R)^4*(infinityBranch (A:R) λ E).eval t := by
  let L:R := oddScale A V
  let r:=reciprocalRoots λ A V
  have H0 : (A:R)*(t-r 0)=λ+(A:R)*t := by
    change (A:R)*(t-(-λ*(↑A⁻¹:R)))=_
    calc _=(A:R)*t+λ*((↑A⁻¹:R)*(A:R)) := by ring
         _=_ := by simp [add_comm]
  have Hj (j:Fin 4) : (-(V j:R))*(t-r j.succ)=1-E j.succ*t := by
    change (-(V j:R))*(t-(↑(V j)⁻¹:R))=_
    rw [hv]
    calc _= (↑(V j)⁻¹:R)*(V j:R)-(V j:R)*t := by ring
         _=_ := by simp
  have Hprod : (∏j:Fin 5,1-E j*t)=∏j:Fin 4,1-E j.succ*t := by
    rw [Fin.prod_univ_succ,hz]; simp
  have hL : L=(A:R)*∏j:Fin 4,-(V j:R) := by simp [L,oddScale]
  have fac : L*(∏j:Fin 5,t-r j)=(infinityBranch (A:R) λ E).eval t := by
    simp only [infinityBranch,eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_one,eval_prod,Hprod]
    rw [hL,Fin.prod_univ_succ]
    calc _=((A:R)*(t-r 0))*((∏j:Fin 4,-(V j:R))*(∏j:Fin 4,t-r j.succ)) := by ring
         _=(λ+(A:R)*t)*(∏j:Fin 4,(-(V j:R))*(t-r j.succ)) := by rw [H0,Finset.prod_mul_distrib]
         _=_ := by simp_rw [Hj]
  have Hs (j:Fin 5) : L*t-oddRoots λ A V j=L*(t-r j) := by change L*t-L*r j=_; ring
  change (oddBranch λ A V).eval (L*t)=L^4*_
  simp only [oddBranch,eval_prod,eval_sub,eval_X,eval_C,Hs,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←fac]
  ring

#print axioms oddBranch_monic
#print axioms oddBranch_degree
#print axioms odd_chart_evaluation
end
end BealCM.FiveFibre.IntegralTower
