import FiveMoveInfinityCoordinates
import FiveMoveInfinityHensel
import FiveGraphDivisorProduct

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Every nonintegral generic point on the good monic odd model is
linearly equivalent, through one explicit principal function, to the
negative sum of five integral point sections. Their reductions are the
five finite branch points. -/
theorem move_nonintegral_point {R K k:Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k]
    (q:R→+*k) (sur:Function.Surjective q) [IsLocalHom q] (I:Ideal R)
    (ker:RingHom.ker q=I) [IsAdicComplete I R]
    (P:R[X]) (mon:P.Monic) (deg:P.natDegree=5) (E:Fin 5→k)
    (inj:Function.Injective E) (roots:∀j,(P.map q).eval (E j)=0)
    (deriv:∀j,(P.map q).derivative.eval (E j)≠0)
    (x y:K) (point:y^2=(P.map (algebraMap R K)).eval x) (outside:¬IsLocalization.IsInteger R x) :
    ∃(U V:Fin 5→R) (z:doubleCover (P.map (algebraMap R K))),
      (∀j,V j^2=P.eval (U j)) ∧ (∀j,q (U j)=E j ∧ q (V j)=0) ∧ z≠0 ∧
      pointIdeal (P.map (algebraMap R K)) x y*
        (∏j:Fin 5,pointIdeal (P.map (algebraMap R K)) (algebraMap R K (U j)) (algebraMap R K (V j)))=
        Ideal.span {z} := by
  let f:=algebraMap R K
  obtain ⟨u,t,hu,ht,zu,zt,sq⟩:=integral_inverse_coordinates q P (by omega) x y point outside
  obtain ⟨v,U,hv,red,iu,tail⟩:=moved_tail_splits q sur I ker P mon deg E inj roots deriv u zu
  let V:=fun j=>t*(U j)^3
  let PK:=P.map f
  let D:K[X]:=C (f t)*X^3
  let L:Option (Fin 5)→K:=fun j=>j.elim x (fun j=>f (U j))
  have hx:x≠0:=by intro e;apply outside;exact ⟨0,by simp [e]⟩
  have inv:x*f u=1:=by rw [hu,mul_inv_cancel₀ hx]
  have fx:f u≠0:=by rw [hu];exact inv_ne_zero hx
  have vx:f (v:R)≠0:=(v.isUnit.map f).ne_zero
  have refl:y=D.eval x:=by
    simp only [D,eval_mul,eval_C,eval_pow,eval_X]
    rw [ht]
    calc y=(y*(x*x⁻¹)^3):=by rw [mul_inv_cancel₀ hx];ring
         _=y*(x⁻¹)^3*x^3:=by ring
  have inject:Function.Injective L:=by
    have sep (j:Fin 5):x≠f (U j):=by intro e;exact outside ⟨U j,e.symm⟩
    intro a b eq
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some j=>exact False.elim (sep j eq)
    | some i=>
      cases b with
      | none=>exact False.elim (sep i eq.symm)
      | some j=>exact congrArg some (iu ((IsFractionRing.injective R K) eq))
  have factors:PK-D^2=C (-(f u)*f (v:R))*(∏j:Option (Fin 5),X-C (L j)):=by
    have eq:=congrArg (Polynomial.map f) (quintic_tail_factor P (by omega) u)
    rw [tail] at eq
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_prod,
      map_C,map_X,Polynomial.map_one] at eq
    have power:D^2=C (f (u*quinticLead P u))*X^6:=by
      rw [←sq,map_pow]
      dsimp only [D]
      ring
    have line:1-C (f u)*X=C (-(f u))*(X-C x):=by
      have h:C (f u)*C x=1:=by rw [←map_mul,mul_comm,inv,C_1]
      simp only [map_neg]
      linear_combination h
    rw [power,eq,line,Fintype.prod_option]
    simp only [L,Option.elim_none,Option.elim_some,map_mul,map_neg]
    ring
  have pts (j:Fin 5):V j^2=P.eval (U j):=by
    have e:=congrArg (Polynomial.eval (U j)) (quintic_tail_factor P (by omega) u)
    have zero:(quinticTail P u).eval (U j)=0:=by
      rw [tail,eval_mul,eval_C,eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp),mul_zero]
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one,zero,mul_zero] at e
    dsimp only [V]
    rw [←sq] at e
    linear_combination -e
  let z:=ycoord PK-algebraMap K[X] (doubleCover PK) D
  have nz:z≠0:=by
    intro e
    have i:=congrArg QuadraticAlgebra.im e
    simp [z,ycoord] at i
  refine ⟨U,V,z,pts,fun j=>⟨red j,by simp [V,zt]⟩,nz,?_⟩
  have eq:=graph_principal_product PK D (-(f u)*f (v:R)) (mul_ne_zero (neg_ne_zero.mpr fx) vx)
    L inject factors
  rw [Fintype.prod_option] at eq
  simp only [L,Option.elim_none,Option.elim_some] at eq
  rw [←refl] at eq
  convert eq using 1
  apply congrArg (fun J=>pointIdeal PK x y*J)
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  simp [D,V,map_mul,map_pow]

#print axioms move_nonintegral_point
end
end BealCM.FiveFibre.GeometricOdd
