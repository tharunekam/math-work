import FiveClosedPoints
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

open Polynomial

namespace BealCM.FiveFibre

/-- At every finite geometric point y−v is a uniformizer. Indeed
(x−u)((x−u)^4−1)=(y−v)(y+v), and the factor beside x−u is a unit in
the local ring because its residue is −1. -/
theorem local_point_uniformizer {k : Type*} [Field k] [CharP k 5]
    (c u v : k) (h : v^2=u^5-u+c) :
    let M := pointIdeal c u v
    letI : M.IsPrime := (point_ideal_maximal c u v h).isPrime
    let L := Localization.AtPrime M
    IsLocalRing.maximalIdeal L = Ideal.span {algebraMap (CurveRing c) L
      (fibreY c-constantMap c v)} := by
  let M := pointIdeal c u v
  haveI : M.IsPrime := (point_ideal_maximal c u v h).isPrime
  let L := Localization.AtPrime M
  let q := algebraMap (CurveRing c) L
  let t := fibreX c-constantMap c u
  let z := fibreY c-constantMap c v
  haveI : CharP (CurveRing c) 5 := charP_of_injective_ringHom (constantMap c).injective 5
  have hprod : t*(t^4-1)=z*(fibreY c+constantMap c v) := by
    have hp := congrArg (constantMap c) h
    simp only [map_pow,map_add,map_sub] at hp
    have ht := sub_pow_char (p:=5) (fibreX c) (constantMap c u)
    dsimp [t,z]
    linear_combination ht+hp-genuine_curve_equation c
  have hnot : t^4-1∉M := by
    rw [show M=RingHom.ker (evalPoint c u v h) from pointIdeal_eq_ker c u v h]
    change evalPoint c u v h (t^4-1)≠0
    simp [t,evalPoint,fibreX,constantMap]
  have hunit : IsUnit (q (t^4-1)) := IsLocalization.map_units L (⟨t^4-1,hnot⟩:M.primeCompl)
  obtain ⟨s,hs⟩ := hunit
  have hm : q t∈Ideal.span ({q z}:Set L) := by
    have hh := congrArg q hprod
    rw [map_mul,map_mul,←hs] at hh
    have he : q t = ((q z*q (fibreY c+constantMap c v))*(↑s⁻¹:L)) := by
      rw [←hh]
      simp [mul_assoc]
    rw [he]
    exact (Ideal.span ({q z}:Set L)).mul_mem_right _
      ((Ideal.span ({q z}:Set L)).mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _)))
  change IsLocalRing.maximalIdeal L = Ideal.span {q z}
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal M L]
  change Ideal.map q (Ideal.span {z} ⊔ Ideal.span {t})=_
  rw [Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
  exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)

/-- The affine special fibre is Dedekind over every algebraically closed
characteristic-five field. This supplies ideal factorization and ClassGroup.mk0
for the actual model, with each nonzero prime already identified as a point. -/
theorem geometric_curve_dedekind {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) : IsDedekindDomain (CurveRing c) := by
  haveI : IsNoetherianRing (CurveRing c) := IsNoetherianRing.of_finite k[X] (CurveRing c)
  haveI : Ring.DimensionLEOne (CurveRing c) := Ring.DimensionLEOne.of_isIntegral k[X] (CurveRing c)
  haveI : IsDedekindDomainDvr (CurveRing c) := {
    is_dvr_at_nonzero_prime := by
      intro P hp hP
      haveI : P.IsMaximal := hP.isMaximal hp
      obtain ⟨u,v,he,peq⟩ := every_maximal_is_point c P
      have hn := IsLocalization.AtPrime.not_isField (CurveRing c) hp (Localization.AtPrime P)
      apply ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hn).out 4 0).mp
      subst P
      refine ⟨⟨_,?_⟩⟩
      exact local_point_uniformizer c u v he
  }
  infer_instance

#print axioms local_point_uniformizer
#print axioms geometric_curve_dedekind
end BealCM.FiveFibre
