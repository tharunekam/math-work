import FiveMoveInfinityPolynomial
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

theorem tail_normalized_monic {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (u:R)
    (v:Rˣ) (hv:(v:R)=quinticLead P u) :
    (C (↑v⁻¹:R)*quinticTail P u).Monic ∧ (C (↑v⁻¹:R)*quinticTail P u).natDegree=5 := by
  have cf : (quinticTail P u).coeff 5 = quinticLead P u := by
    simp only [quinticTail, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num [quinticLead]
  have deg:(quinticTail P u).natDegree=5:=natDegree_eq_of_le_of_coeff_ne_zero
    (by unfold quinticTail;compute_degree!) (by rw [cf,←hv];exact v.ne_zero)
  have lc:(quinticTail P u).leadingCoeff=(v:R):=by rw [leadingCoeff,deg,cf,←hv]
  exact ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [lc];simp),
    (natDegree_C_mul_of_isUnit (v⁻¹).isUnit _).trans deg⟩

/-- Complete local rings lift every listed simple closed root of a monic
polynomial. The chosen representatives and residue map are explicit. -/
theorem lift_simple_roots {R k ι:Type*} [CommRing R] [IsDomain R] [Field k] [Fintype ι]
    (q:R→+*k) (sur:Function.Surjective q) (I:Ideal R) (K:RingHom.ker q=I)
    [IsAdicComplete I R] (P:R[X]) (mon:P.Monic) (E:ι→k)
    (roots:∀j,(P.map q).eval (E j)=0) (deriv:∀j,(P.map q).derivative.eval (E j)≠0) :
    ∃e:ι→R,(∀j,P.eval (e j)=0) ∧ ∀j,q (e j)=E j := by
  have one (j:ι):∃a:R,P.eval a=0 ∧ q a=E j:=by
    obtain ⟨a,ha⟩:=sur (E j)
    have root:P.eval a∈I:=by
      rw [←K,RingHom.mem_ker,←Polynomial.eval₂_at_apply,←Polynomial.eval_map,ha]
      exact roots j
    have unit:IsUnit (Ideal.Quotient.mk I (P.derivative.eval a)):=by
      have:I.IsMaximal:=by rw [←K];exact RingHom.ker_isMaximal_of_surjective q sur
      let:Field (R⧸I):=Ideal.Quotient.field I
      apply isUnit_iff_ne_zero.mpr
      intro z
      have ker:P.derivative.eval a∈RingHom.ker q:=by rw [K];exact Ideal.Quotient.eq_zero_iff_mem.mp z
      have dz:q (P.derivative.eval a)=0:=ker
      rw [←Polynomial.eval₂_at_apply,←Polynomial.eval_map,←Polynomial.derivative_map,ha] at dz
      exact deriv j dz
    obtain ⟨b,hb,er⟩:=HenselianRing.is_henselian (I:=I) P mon a root unit
    have e:q (b-a)=0:=by apply RingHom.mem_ker.mp;rw [K];exact er
    exact ⟨b,hb,by rw [map_sub,ha,sub_eq_zero] at e;exact e⟩
  choose e he using one
  exact ⟨e,fun j=>(he j).1,fun j=>(he j).2⟩

theorem monic_factor_from_distinct_roots {R ι:Type*} [CommRing R] [IsDomain R] [Fintype ι]
    (P:R[X]) (mon:P.Monic) (e:ι→R) (inj:Function.Injective e)
    (he:∀j,P.eval (e j)=0) (deg:P.natDegree=Fintype.card ι) :
    P = Finset.univ.prod (fun j : ι => X - C (e j)) := by
  classical
  let E:ι↪R:=⟨e,inj⟩
  let U:=Finset.univ.map E
  have roots:P.roots=U.val:=roots_eq_of_natDegree_le_card_of_ne_zero
    (by intro a ha;obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp ha;exact he j) (by simp [U,deg]) mon.ne_zero
  have card:P.roots.card=P.natDegree:=by simp [roots,U,deg]
  have fac:=prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon card
  rw [roots] at fac
  change U.prod (fun a=>X-C a)=P at fac
  simpa [U,E] using fac.symm

/-- The five points replacing a nonintegral point can all be chosen in
the same complete local coefficient ring. Their reductions are exactly
the five simple branch residues of the original model. -/
theorem moved_tail_splits {R k:Type*} [CommRing R] [IsDomain R] [Field k]
    (q:R→+*k) (sur:Function.Surjective q) [IsLocalHom q] (I:Ideal R)
    (K:RingHom.ker q=I) [IsAdicComplete I R] (P:R[X]) (mon:P.Monic) (deg:P.natDegree=5)
    (E:Fin 5→k) (inj:Function.Injective E) (roots:∀j,(P.map q).eval (E j)=0)
    (deriv:∀j,(P.map q).derivative.eval (E j)≠0) (u:R) (zero:q u=0) :
    ∃(v:Rˣ) (e:Fin 5→R), (v:R)=quinticLead P u ∧
      (∀j,q (e j)=E j) ∧ Function.Injective e ∧
      quinticTail P u=C (v:R)*Finset.univ.prod (fun j : Fin 5 => X - C (e j)) := by
  obtain ⟨v,hv,red⟩:=normalized_tail q P mon deg u zero
  obtain ⟨mono,dgr⟩:=tail_normalized_monic P u v hv
  let Q:=C (↑v⁻¹:R)*quinticTail P u
  obtain ⟨e,he,er⟩:=lift_simple_roots q sur I K Q mono E
    (by intro j;rw [red];exact roots j) (by intro j;rw [red];exact deriv j)
  have ie:Function.Injective e:=by intro i j h;apply inj;rw [←er,←er,h]
  have fac:=monic_factor_from_distinct_roots Q mono e ie he (by simpa using dgr)
  refine ⟨v,e,hv,er,ie,?_⟩
  calc quinticTail P u=C (v:R)*Q:=by
         dsimp [Q];rw [←mul_assoc,←map_mul,Units.mul_inv,C_1,one_mul]
       _=C (v:R)*Finset.univ.prod (fun j : Fin 5 => X - C (e j)):=by rw [fac]

#print axioms tail_normalized_monic
#print axioms lift_simple_roots
#print axioms moved_tail_splits
end
end BealCM.FiveFibre.GeometricOdd
