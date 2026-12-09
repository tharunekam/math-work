import FiveDoubleCoverBase
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Away.Basic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The fraction field of a DVR is obtained by inverting just one actual
uniformizer. -/
theorem dvr_fraction_away {R K:Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {π:R} (hp:Irreducible π) :
    IsLocalization.Away π K := by
  let f:=algebraMap R K
  have inj:=IsFractionRing.injective R K
  apply IsLocalization.Away.mk
  · exact isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using inj.ne hp.ne_zero)
  · intro z
    obtain ⟨x,y,hy,H⟩:=IsFractionRing.div_surjective (A:=R) z
    obtain ⟨n,u,he⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp hy) hp
    have hyK:f y≠0:=by simpa only [map_zero] using inj.ne (mem_nonZeroDivisors_iff_ne_zero.mp hy)
    have hzy:z*f y=f x:=(eq_div_iff hyK).mp H.symm
    refine ⟨n,x*(↑u⁻¹:R),?_⟩
    apply mul_right_cancel₀ (u.isUnit.map f).ne_zero
    calc z*(f π)^n*f u=z*f y:=by rw [he,map_mul,map_pow]; ring
         _=f x:=hzy
         _=f (x*(↑u⁻¹:R))*f u:=by rw [←map_mul,mul_assoc,Units.inv_mul,mul_one]
  · intro a b h
    exact ⟨0,by rw [inj h]⟩

private theorem polynomial_clear_power {R K:Type*} [CommRing R] [CommRing K] [Algebra R K]
    (π:R) [IsLocalization.Away π K] (U:K[X]) :
    ∃(n:ℕ)(P:R[X]),U*(C (algebraMap R K π))^n=P.map (algebraMap R K) := by
  obtain ⟨d,⟨n,hn⟩,he⟩:=IsLocalization.integerNormalization_spec (Submonoid.powers π) U
  refine ⟨n,_,?_⟩
  rw [he,←hn]
  ext j
  rw [←Polynomial.C_pow,coeff_mul_C,coeff_smul,Algebra.smul_def,map_pow]
  ring

/-- A rank-two integral double cover has the predicted generic fibre:
inverting the vertical parameter is exactly coefficientwise passage
to the fraction field. The two polynomial denominators are cleared
simultaneously. -/
theorem double_cover_generic_localization {R K:Type*} [CommRing R] [CommRing K]
    [Algebra R K] (π:R) [IsLocalization.Away π K] (f_inj:Function.Injective (algebraMap R K))
    (P:R[X]) :
    let f:=algebraMap R K
    let B:=doubleCover P
    let D:=doubleCover (P.map f)
    let g:=doubleCoverMap f P (P.map f) rfl
    letI : Algebra B D:=g.toAlgebra
    IsLocalization.Away (algebraMap R[X] B (C π)) D := by
  let f:=algebraMap R K
  let B:=doubleCover P
  let D:=doubleCover (P.map f)
  let g:=doubleCoverMap f P (P.map f) rfl
  letI : Algebra B D:=g.toAlgebra
  let p:B:=algebraMap R[X] B (C π)
  let pK:K[X]:=C (f π)
  have gp : g p=algebraMap K[X] D pK := QuadraticAlgebra.ext (by simp [g,p,pK,doubleCoverMap]) (by simp [g,p,pK,doubleCoverMap])
  apply IsLocalization.Away.mk
  · change IsUnit (g p)
    rw [gp]
    exact ((IsLocalization.Away.algebraMap_isUnit π).map (C:K→+*K[X])).map (algebraMap K[X] D)
  · intro z
    obtain ⟨m,Q,hQ⟩:=polynomial_clear_power π z.re
    obtain ⟨n,U,hU⟩:=polynomial_clear_power π z.im
    refine ⟨m+n,(⟨Q*C (π^n),U*C (π^m)⟩:B),?_⟩
    change z*(g p)^(m+n)=g _
    rw [gp,←map_pow]
    apply QuadraticAlgebra.ext
    · change (z*(algebraMap K[X] D (pK^(m+n)))).re=(Q*C (π^n)).map f
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
        mul_zero,add_zero,Polynomial.map_mul,map_C,map_pow]
      calc z.re*pK^(m+n)=(z.re*pK^m)*pK^n:=by rw [pow_add]; ring
           _=_:=by rw [hQ]; simp [pK]
    · change (z*(algebraMap K[X] D (pK^(m+n)))).im=(U*C (π^m)).map f
      simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
        mul_zero,zero_mul,add_zero,zero_add,Polynomial.map_mul,map_C,map_pow]
      calc z.im*pK^(m+n)=(z.im*pK^n)*pK^m:=by rw [pow_add]; ring
           _=_:=by rw [hU]; simp [pK]
  · intro x y he
    have er:=congrArg QuadraticAlgebra.re he
    have ei:=congrArg QuadraticAlgebra.im he
    have eq:x=y:=QuadraticAlgebra.ext ((Polynomial.map_injective f f_inj) er)
      ((Polynomial.map_injective f f_inj) ei)
    exact ⟨0,by rw [eq]⟩

#print axioms dvr_fraction_away
#print axioms double_cover_generic_localization
end
end BealCM.FiveFibre.IntegralTower
