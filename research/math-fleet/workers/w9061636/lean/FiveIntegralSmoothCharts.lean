import FiveRegisteredInertia
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def affineBranch {R : Type*} [CommRing R] (A lambda : R) (E : Fin 5→R) : R[X] :=
  (C A+C lambda*X)*(∏j:Fin 5,X-C (E j))
def infinityBranch {R : Type*} [CommRing R] (A lambda : R) (E : Fin 5→R) : R[X] :=
  (C lambda+C A*X)*(∏j:Fin 5,1-C (E j)*X)

/-- The integral affine and reciprocal branch equations agree under the
line-bundle transition s=t³v, including when the top coefficient is a nonunit. -/
theorem binary_chart_overlap {R : Type*} [CommRing R] (A lambda : R) (E : Fin 5→R)
    (x t : R) (ht : t*x=1) :
    (infinityBranch A lambda E).eval t=t^6*(affineBranch A lambda E).eval x := by
  have hf (j:Fin 5) : 1-E j*t=t*(x-E j) := by linear_combination -ht
  simp only [infinityBranch,affineBranch,eval_mul,eval_add,eval_sub,eval_prod,eval_C,eval_X,eval_one]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  linear_combination -(t^5*lambda*(∏j:Fin 5,x-E j))*ht

private theorem reciprocal_orbit {R : Type*} [CommRing R] [CharP R 5] (m : ZMod 5→+*R) (t : R) :
    (∏j:Fin 5,1-m (show ZMod 5 from j)*t)=1-t^4 := by
  have h₅ : (5:R)=0 := CharP.cast_eq_zero R 5
  let a : Fin 5→R := ![0,1,2,3,4]
  have he : (fun j:Fin 5=>m (show ZMod 5 from j))=a := by
    funext j; fin_cases j <;> norm_num [a]
  change (∏j:Fin 5,1-(fun j:Fin 5=>m (show ZMod 5 from j)) j*t)=_
  rw [he]
  simp [a,Fin.prod_univ_succ]
  <;> linear_combination (-2*t+7*t^2-10*t^3+5*t^4)*h₅

/-- Full identities of polynomials after reduction, valid over every
field extension. In particular the asserted geometric equations hold at
all extension-valued points and both derivatives are units. -/
theorem reduced_chart_polynomials {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R→+*k) (A lambda : R) (E : Fin 5→R) (hA : red A=1) (hλ : red lambda=0)
    (hE : ∀j,red (E j)=(j.val:k)) :
    (affineBranch A lambda E).map red=X^5-X ∧ (infinityBranch A lambda E).map red=X-X^5 := by
  let m : ZMod 5→+*k[X] := C.comp (ZMod.castHom (by decide : 5∣5) k)
  have h (j:Fin 5) : C (red (E j))=m (show ZMod 5 from j) := by
    rw [hE]; fin_cases j <;> norm_num [m]
  constructor
  · simp only [affineBranch,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,map_prod,
      Polynomial.map_sub,hA,hλ,C_1,C_0,zero_mul,add_zero,one_mul]
    simp_rw [h]
    exact orbit_factor m X
  · simp only [infinityBranch,Polynomial.map_mul,Polynomial.map_add,map_C,map_X,map_prod,
      Polynomial.map_sub,Polynomial.map_one,hA,hλ,C_1,C_0,one_mul,zero_add]
    simp_rw [h]
    rw [reciprocal_orbit]
    ring

theorem reduced_derivatives {k : Type*} [Field k] [CharP k 5] :
    derivative ((X:k[X])^5-X)= -1 ∧ derivative (X-(X:k[X])^5)=1 := by
  have h₅ : (5:k[X])=0 := CharP.cast_eq_zero _ 5
  simp [derivative_X_pow,h₅]

/-- The genuine registered mixed-characteristic ring has two integral
normalized charts with canonical geometric special fibre. -/
theorem registered_two_geometric_charts (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let b := betaB a
    let lambda := zetaB a-1
    let u := constant a (k:ℤ_[5])
    ∃ (s : ℤ_[5]) (r D : Fin 5→BinaryRing a) (bi : BinaryRing a),
      let A := (r 0-constant a s)*bi
      let E := fun j=>D j*bi
      sextic u (constant a a)=(X-C (constant a s))*(∏j:Fin 5,X-C (r j)) ∧
      b*bi=1 ∧
      (affineBranch A lambda E).map (residue a)=X^5-X ∧
      (infinityBranch A lambda E).map (residue a)=X-X^5 := by
  let a := -12*(y:ℤ_[5])
  have ha : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨s,r,D,fac,hs,hr,_,_,he,_,_⟩ := registered_full_sextic y k hc
  obtain ⟨bi,hbi⟩ := inverse_beta a ha
  have hri := congrArg (residue a) hbi
  simp only [map_mul,map_one] at hri
  have hA : residue a ((r 0-constant a s)*bi)=1 := by
    rw [map_mul,map_sub,hr,hs,sub_zero,hri]
  have hE (j:Fin 5) : residue a (D j*bi)=(j.val:ZMod 5) := by
    rw [map_mul,he]
    calc _=(residue a (betaB a)*residue a bi)*(j.val:ZMod 5) := by ring
         _=_ := by rw [hri,one_mul]
  exact ⟨s,r,D,bi,fac,hbi,reduced_chart_polynomials (residue a) _ _ _ hA (by simp) hE⟩

#print axioms binary_chart_overlap
#print axioms reduced_derivatives
#print axioms registered_two_geometric_charts
end
end BealCM.FiveFibre.IntegralTower
