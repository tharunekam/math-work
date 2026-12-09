import FiveGenericPrimitiveFunction
import FivePoleTruncation
import FiveChartGenericLocalization
import FiveOddDomain
import Mathlib.Algebra.Polynomial.Monic

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard Normalization

/-- A nonzero generic regular function has a primitive integral
representative generating the same principal generic ideal. -/
theorem primitive_generic_generator {R K:Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (π:R) (hn:¬IsUnit π)
    (P:R[X]) (z:doubleCover (P.map (algebraMap R K))) (hz:z≠0) :
    let f:=algebraMap R K
    let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
    let inc:=doubleCoverMap f P (P.map f) rfl
    let red:=doubleCoverMap q P (P.map q) rfl
    ∃g:doubleCover P,red g≠0 ∧ Ideal.span {inc g}=Ideal.span {z} := by
  let f:=algebraMap R K
  let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
  let inc:=doubleCoverMap f P (P.map f) rfl
  let red:=doubleCoverMap q P (P.map q) rfl
  have coord:z.re≠0 ∨ z.im≠0:=by
    by_contra! h
    exact hz (QuadraticAlgebra.ext h.1 h.2)
  obtain ⟨D,d,U,V,hD,hd,eu,ev,primitive⟩:=primitive_generic_pair π hn z.re z.im coord
  let g:doubleCover P:=⟨U,V⟩
  have nonzero:red g≠0:=by
    intro e
    have re:U.map q=0:=congrArg QuadraticAlgebra.re e
    have im:V.map q=0:=congrArg QuadraticAlgebra.im e
    exact primitive.elim (fun h=>h re) (fun h=>h im)
  have eq:scalar (P.map f) (f D)*z=scalar (P.map f) (f d)*inc g:=by
    apply QuadraticAlgebra.ext
    · simpa [scalar,inc,g,doubleCoverMap,QuadraticAlgebra.re_mul] using eu
    · simpa [scalar,inc,g,doubleCoverMap,QuadraticAlgebra.im_mul] using ev
  have unit (r:R) (hr:r≠0):IsUnit (scalar (P.map f) (f r)):=
    (isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using (IsFractionRing.injective R K).ne hr)).map
      (scalar (P.map f))
  refine ⟨g,nonzero,?_⟩
  calc Ideal.span {inc g}=Ideal.span {scalar (P.map f) (f d)*inc g}:=
         (Ideal.span_singleton_mul_left_unit (unit d hd) _).symm
       _=Ideal.span {scalar (P.map f) (f D)*z}:=by rw [eq]
       _=Ideal.span {z}:=Ideal.span_singleton_mul_left_unit (unit D hD) _

/-- A principal power relation for horizontal ideals on the genuine
generic fibre lifts to a primitive integral principal relation. The
monic conjugate projection excludes all vertical components. -/
theorem horizontal_integral_power_generator {R K:Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (π:R) (hp:Irreducible π) (P H:R[X]) (mon:P.Monic) (deg:P.natDegree=5) (hH:H.Monic)
    (I J:Ideal (doubleCover P))
    (pair:I*J=Ideal.span {algebraMap R[X] (doubleCover P) H}) (p:ℕ)
    (z:doubleCover (P.map (algebraMap R K))) (hz:z≠0)
    (gen:(I.map (doubleCoverMap (algebraMap R K) P (P.map (algebraMap R K)) rfl))^p=Ideal.span {z}) :
    let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
    ∃g:doubleCover P,doubleCoverMap q P (P.map q) rfl g≠0 ∧ I^p=Ideal.span {g} := by
  let B:=doubleCover P
  let f:=algebraMap R K
  let D:=doubleCover (P.map f)
  let inc:=doubleCoverMap f P (P.map f) rfl
  let q:=Ideal.Quotient.mk (Ideal.span ({π}:Set R))
  let red:=doubleCoverMap q P (P.map q) rfl
  let τ:=scalar P π
  let a:=algebraMap R[X] B H
  haveI:IsDomain B:=odd_chart_domain P deg
  letI:Algebra B D:=inc.toAlgebra
  haveI:IsLocalization.Away π K:=dvr_fraction_away hp
  haveI:IsLocalization.Away τ D:=double_cover_generic_localization π (IsFractionRing.injective R K) P
  have maximal:(Ideal.span ({π}:Set R)).IsMaximal:=by
    rw [←(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp]
    infer_instance
  haveI:(Ideal.span ({π}:Set R)).IsMaximal:=maximal
  letI:Field (R⧸Ideal.span ({π}:Set R)):=Ideal.Quotient.field _
  haveI:IsDomain (doubleCover (P.map q)):=odd_chart_domain _ ((mon.natDegree_map q).trans deg)
  have nonτ:τ≠0:=by
    intro e
    have re:=congrArg QuadraticAlgebra.re e
    apply hp.ne_zero
    have ce:C π=0:=by simpa [τ,scalar] using re
    exact C_eq_zero.mp ce
  have ker:RingHom.ker red=Ideal.span {τ}:=by
    ext v
    change red v=0 ↔ v∈Ideal.span {τ}
    rw [Ideal.mem_span_singleton,scalar_dvd_iff_coeff]
    rw [doubleCoverMap_kernel]
    simp [q,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have ra:red a≠0:=by
    intro e
    have re:H.map q=0:=by simpa [red,a,doubleCoverMap] using congrArg QuadraticAlgebra.re e
    exact (hH.map q).ne_zero re
  have principal (g:B) (rg:red g≠0):saturatedAt τ (Ideal.span {g}):=by
    have H:=primitive_product_saturated red τ g nonτ ker rg (⊤:Ideal B) (fun _ _=>Submodule.mem_top)
    simpa using H
  have pairpow:I^p*J^p=Ideal.span {a^p}:=by rw [←mul_pow,pair,Ideal.span_singleton_pow]
  have sap:saturatedAt τ (I^p):=factor_of_saturated_principal τ (a^p)
    (fun e=>(pow_ne_zero p ra) (by rw [←map_pow,e,map_zero])) _ _ pairpow
      (principal _ (by rw [map_pow];exact pow_ne_zero p ra))
  obtain ⟨g,rg,span⟩:=primitive_generic_generator π hp.not_isUnit P z hz
  refine ⟨g,rg,saturated_eq_of_generic_eq τ _ _ sap (principal g rg) ?_⟩
  change (I^p).map inc=(Ideal.span {g}).map inc
  rw [Ideal.map_pow,gen,Ideal.map_span,Set.image_singleton]
  exact span.symm

#print axioms primitive_generic_generator
#print axioms horizontal_integral_power_generator
end
end BealCM.FiveFibre.OddPole
