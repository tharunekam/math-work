import FiveGenericOddPoints
import FiveHorizontalSections
import Mathlib.RingTheory.DedekindDomain.Dvr

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower FormalPicard

/-- In the local chart, one of the two partial derivatives is a unit.
The secant equation then generates the maximal ideal by the other
coordinate difference. -/
theorem secant_local_principal {A:Type*} [CommRing A] (t z b c:A)
    (e:t*b=z*c) (unit:IsUnit b ∨ IsUnit c) :
    ∃G:A,Ideal.span {z} ⊔ Ideal.span {t}=Ideal.span {G} := by
  have factor {a x u v:A} (eq:a*u=x*v) (h:IsUnit u):x∣a:=by
    obtain ⟨w,hw⟩:=h
    refine ⟨v*(↑w⁻¹:A),?_⟩
    calc a=(a*u)*(↑w⁻¹:A):=by rw [←hw];simp [mul_assoc]
         _=x*(v*(↑w⁻¹:A)):=by rw [eq,mul_assoc]
  rcases unit with hb|hc
  · exact ⟨z,sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (factor e hb))⟩
  · exact ⟨t,sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (factor e.symm hc))⟩

theorem local_point_principal {k:Type*} [Field k] (P:k[X]) (u v:k) (rel:v^2=P.eval u)
    (smooth:P.derivative.eval u≠0 ∨ 2*v≠0) :
    let M:=pointIdeal P u v
    letI:M.IsPrime:=(point_maximal P u v rel).isPrime
    let L:=Localization.AtPrime M
    ∃G:L,IsLocalRing.maximalIdeal L=Ideal.span {G} := by
  let M:=pointIdeal P u v
  have:M.IsPrime:=(point_maximal P u v rel).isPrime
  let L:=Localization.AtPrime M
  let q:=algebraMap (doubleCover P) L
  let a:=algebraMap k[X] (doubleCover P)
  let t:=xcoord P-scalar P u
  let z:=ycoord P-scalar P v
  let w:=ycoord P+scalar P v
  obtain ⟨D,hD,du⟩:=secant_and_derivative P u
  have sq:(ycoord P)^2=a P:=by
    change (QuadraticAlgebra.omega:doubleCover P)^2=_
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk];rfl
  have v2:(scalar P v)^2=a (C (P.eval u)):=by rw [←rel,map_pow,map_pow];rfl
  have he:=congrArg a hD
  simp only [map_sub,map_mul] at he
  have line:t*a D=z*w:=by
    change (a X-a (C u))*a D=(ycoord P-scalar P v)*(ycoord P+scalar P v)
    linear_combination -he-sq+v2
  have invert (b:doubleCover P) (hb:evalPoint P u v rel b≠0):IsUnit (q b):=by
    have nb:b∉M:=by
      change b∉pointIdeal P u v
      rw [point_kernel P u v rel];exact hb
    exact IsLocalization.map_units L (⟨b,nb⟩:M.primeCompl)
  have unit:IsUnit (q (a D)) ∨ IsUnit (q w):=by
    rcases smooth with hd|hv
    · left; apply invert;simpa [a,evalPoint,du] using hd
    · right;apply invert;simpa [w,evalPoint,ycoord,scalar,two_mul] using hv
  have relation:q t*q (a D)=q z*q w:=by simpa only [map_mul] using congrArg q line
  obtain ⟨G,eg⟩:=secant_local_principal _ _ _ _ relation unit
  refine ⟨G,?_⟩
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal M L]
  change (Ideal.span {z} ⊔ Ideal.span {t}).map q=_
  rw [Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  exact eg

/-- The smooth geometric odd quintic coordinate ring is Dedekind in
every characteristic where its displayed partial derivatives do not
vanish simultaneously. -/
theorem smooth_odd_dedekind {k:Type*} [Field k] [IsAlgClosed k] (P:k[X]) (hp:P.natDegree=5)
    (smooth:∀u v:k,v^2=P.eval u→P.derivative.eval u≠0 ∨ 2*v≠0) :
    IsDedekindDomain (doubleCover P) := by
  have : IsDomain (doubleCover P):=odd_chart_domain P hp
  have : IsNoetherianRing (doubleCover P):=IsNoetherianRing.of_finite k[X] (doubleCover P)
  have : Ring.DimensionLEOne (doubleCover P):=Ring.DimensionLEOne.of_isIntegral k[X] (doubleCover P)
  have : IsDedekindDomainDvr (doubleCover P):={
    is_dvr_at_nonzero_prime:=by
      intro M nz prime
      have:M.IsMaximal:=prime.isMaximal nz
      obtain ⟨u,v,rel,eq⟩:=maximal_is_point P M
      have nf:=IsLocalization.AtPrime.not_isField (doubleCover P) nz (Localization.AtPrime M)
      apply ((IsDiscreteValuationRing.TFAE (Localization.AtPrime M) nf).out 4 0).mp
      subst M
      obtain ⟨G,eg⟩:=local_point_principal P u v rel (smooth _ _ rel)
      exact ⟨⟨G,eg⟩⟩ }
  infer_instance

/-- A product of five distinct monic branch factors supplies the exact
smoothness hypotheses over any algebraically closed field of odd
characteristic. -/
theorem split_odd_dedekind {k:Type*} [Field k] [IsAlgClosed k] (two:(2:k)≠0)
    (E:Fin 5→k) (inj:Function.Injective E) :
    IsDedekindDomain
      (doubleCover (Finset.univ.prod (fun j : Fin 5 => X - C (E j)))) := by
  classical
  let P : k[X] := Finset.univ.prod (fun j : Fin 5 => X - C (E j))
  have deg:P.natDegree=5:=by
    change (Finset.univ.prod (fun j : Fin 5 => X - C (E j))).natDegree = 5
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  apply smooth_odd_dedekind P deg
  intro u v rel
  by_cases hv:v=0
  · left
    have h0 : Finset.univ.prod (fun j : Fin 5 => u - E j) = 0 := by
      simpa [P, hv, eval_prod] using rel.symm
    obtain ⟨j,_,e⟩:=Finset.prod_eq_zero_iff.mp h0
    obtain rfl:=sub_eq_zero.mp e
    let B : k[X] := (Finset.univ.erase j).prod (fun i : Fin 5 => X - C (E i))
    have fac:P=(X-C (E j))*B:=(Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have nz:B.eval (E j)≠0:=by
      simp only [B,eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi=>sub_ne_zero.mpr (fun e=>(Finset.mem_erase.mp hi).1 (inj e).symm))
    rw [fac]
    simpa [derivative_mul] using nz
  · exact Or.inr (mul_ne_zero two hv)

#print axioms local_point_principal
#print axioms smooth_odd_dedekind
#print axioms split_odd_dedekind
end
end BealCM.FiveFibre.GeometricOdd
