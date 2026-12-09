import FiveRegisteredUniformizer
import FiveNormalizedOrder
import FiveNormalizationResidue
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The integral tower is an iterated quotient of three polynomial rings. -/
theorem binary_noetherian (a:ℤ_[5]) : IsNoetherianRing (BinaryRing a) := by
  haveI : IsNoetherianRing (Cyclo ℤ_[5]) := inferInstanceAs
    (IsNoetherianRing ((ℤ_[5])[X] ⧸ Ideal.span {fifthCycloPoly ℤ_[5]}))
  haveI : IsNoetherianRing (KummerRing a) := inferInstanceAs
    (IsNoetherianRing ((Cyclo ℤ_[5])[X] ⧸ Ideal.span {radicalPoly 5 (baseMap ℤ_[5] a)}))
  exact inferInstanceAs
    (IsNoetherianRing ((KummerRing a)[X] ⧸ Ideal.span {radicalPoly 2 (zetaK a-1)}))


/-- Adjoining d²/η³ to the explicit integral base gives a DVR with the
same fraction field, with no auxiliary regularity assumption on the order. -/
theorem registered_normalization_data (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    let f := algebraMap A F
    let d := betaB a-constant a a
    let e := eta a
    let π := (f d)^2/(f e)^3
    let S := Algebra.adjoin A ({π}:Set F)
    let s : S := ⟨π,Algebra.subset_adjoin rfl⟩
    IsDiscreteValuationRing S ∧ IsFractionRing S F ∧ Module.Finite A S ∧
      Associated (5:S) (s^40) ∧ Nonempty (ZMod 5≃+*(S ⧸ Ideal.span ({s}:Set S))) := by
  let a := -12*(y:ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  let f := algebraMap A F
  let d := betaB a-constant a a
  let e := eta a
  let π := (f d)^2/(f e)^3
  let S := Algebra.adjoin A ({π}:Set F)
  let s : S := ⟨π,Algebra.subset_adjoin rfl⟩
  let g := algebraMap A S
  obtain ⟨u,v,h5π,h8π,h40π⟩ := registered_uniformizer y hc
  let w : Aˣ := u^16/v^15
  have wmul : (w:A)*(v:A)^15=(u:A)^16 :=
    congrArg (fun t:Aˣ=>(t:A)) (div_mul_cancel (u^16) (v^15))
  have eint : π^40=f (5*(w:A)) := by
    apply mul_right_cancel₀ (pow_ne_zero 15 (v.isUnit.map f).ne_zero)
    calc π^40*(f v)^15=5*(f u)^16 := h40π
         _=f (5*((w:A)*(v:A)^15)) := by rw [wmul]; simp
         _=f (5*(w:A))*(f v)^15 := by simp [mul_assoc]
  have hi : IsIntegral A π := ⟨X^40-C (5*(w:A)),monic_X_pow_sub_C _ (by decide : 40≠0),
    by simp [eint]⟩
  haveI : Module.Finite A S := Algebra.finite_adjoin_simple_of_isIntegral hi
  haveI : IsNoetherianRing A := binary_noetherian a
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite A S
  have hs5 : s^5*(g v)^2=g e*(g u)^2 := Subtype.ext h5π
  have hs8 : s^8*(g v)^3=g d*(g u)^3 := Subtype.ext h8π
  have hs40 : s^40=g 5*g w := Subtype.ext (by simpa only [map_mul] using eint)
  haveI := binary_complete a
  have hJ : (5:A)∈(⊥:Ideal A).jacobson :=
    IsAdicComplete.le_jacobson_bot (Ideal.span ({5}:Set A)) (Ideal.subset_span (by simp))
  have hsJ := Normalization.integral_jacobson_power hJ s (g w) 40 hs40
  have hs0 : s≠0 := by
    intro h
    have H := congrArg (fun z:S=>(z:F)) hs40
    change π^40=f 5*f w at H
    have Hπ : π=0 := congrArg Subtype.val h
    rw [Hπ,zero_pow (by decide : 40≠0)] at H
    have hf5 : f 5≠0 := by
      simpa only [map_zero] using (IsFractionRing.injective A F).ne (registered_five_ne_zero y hc)
    exact (mul_ne_zero hf5 (w.isUnit.map f).ne_zero) H.symm
  let I := Ideal.span ({s}:Set S)
  let Q := S ⧸ I
  let q := Ideal.Quotient.mk I
  let H := q.comp g
  have hqs : q s=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h5 : (5:Q)=0 := by
    apply ((w.isUnit.map g).map q).mul_left_eq_zero.mp
    have h := congrArg q hs40
    simpa only [map_mul,map_pow,map_ofNat,hqs,zero_pow (by decide : 40≠0)] using h.symm
  have hE : H e=0 := by
    apply (((u.isUnit.map g).map q).pow 2).mul_left_eq_zero.mp
    have h := congrArg q hs5
    simpa only [H,RingHom.comp_apply,map_mul,map_pow,hqs,zero_pow (by decide : 5≠0),zero_mul] using h.symm
  have hD : H d=0 := by
    apply (((u.isUnit.map g).map q).pow 3).mul_left_eq_zero.mp
    have h := congrArg q hs8
    simpa only [H,RingHom.comp_apply,map_mul,map_pow,hqs,zero_pow (by decide : 8≠0),zero_mul] using h.symm
  have factors := binary_scalar_image a H h5 hD hE
  have hsur : Function.Surjective (primeScalar h5) := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r,hr⟩ := Normalization.adjoin_residue_scalar (R:=A) π z
    exact ⟨residue a r,(DFunLike.congr_fun factors r).symm.trans hr.symm⟩
  have hI : I≠⊤ := by
    have L : I≤(⊥:Ideal S).jacobson := (Ideal.span_singleton_le_iff_mem _).mpr hsJ
    intro Htop
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp (top_le_iff.mp (Htop ▸ L)))
  haveI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI
  exact ⟨Normalization.dvr_of_scalar_residue s hs0 hsJ _ hsur,
    Normalization.intermediate_fraction_field S,inferInstance,
    ⟨Units.map g.toMonoidHom w,by simpa only [map_ofNat] using hs40.symm⟩,
    ⟨RingEquiv.ofBijective (primeScalar h5) ⟨(primeScalar h5).injective,hsur⟩⟩⟩

/-- The finite normalized order has the same fraction field as the original
integral model. -/
theorem registered_normalized_order (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    let f := algebraMap A F
    let d := betaB a-constant a a
    let e := eta a
    let π := (f d)^2/(f e)^3
    let S := Algebra.adjoin A ({π}:Set F)
    IsDiscreteValuationRing S ∧ IsFractionRing S F ∧ Module.Finite A S := by
  obtain ⟨hD,hF,hfin,_,_⟩ := registered_normalization_data y hc
  exact ⟨hD,hF,hfin⟩

#print axioms registered_normalization_data
#print axioms registered_normalized_order
end
end BealCM.FiveFibre.IntegralTower
