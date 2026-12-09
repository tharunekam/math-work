import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- Every element in the enlarged order reduces to an element of its old
order modulo the single new generator. This uses the actual subalgebra. -/
theorem adjoin_residue_scalar {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (π : F) :
    let S := Algebra.adjoin R ({π}:Set F)
    let s : S := ⟨π,Algebra.subset_adjoin rfl⟩
    let q := Ideal.Quotient.mk (Ideal.span ({s}:Set S))
    ∀ z:S,∃r:R,q z=q (algebraMap R S r) := by
  let S := Algebra.adjoin R ({π}:Set F)
  let s : S := ⟨π,Algebra.subset_adjoin rfl⟩
  let I := Ideal.span ({s}:Set S)
  let q := Ideal.Quotient.mk I
  change ∀ z : S, ∃ r : R, q z = q (algebraMap R S r)
  rintro ⟨z,hz⟩
  apply Algebra.adjoin_induction (p:=fun z hz=>∃r:R,q ⟨z,hz⟩=q (algebraMap R S r))
    (s:=({π}:Set F)) _ _ _ _ hz
  · intro x hx
    obtain rfl : x=π := Set.mem_singleton_iff.mp hx
    exact ⟨0,by rw [map_zero,map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)⟩
  · intro r
    exact ⟨r,rfl⟩
  · rintro x y hx hy ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    change q ((⟨x,hx⟩:S)+(⟨y,hy⟩:S))=_
    rw [map_add,ha,hb,map_add,map_add]
  · rintro x y hx hy ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,?_⟩
    change q ((⟨x,hx⟩:S)*(⟨y,hy⟩:S))=_
    rw [map_mul,ha,hb,map_mul,map_mul]

/-- Radicals of elements in the old Jacobson radical stay topologically
nilpotent after a finite integral extension. -/
theorem integral_jacobson_power {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] {p:R} (hp:p∈(⊥:Ideal R).jacobson)
    (π t:S) (n:ℕ) (e:π^n=algebraMap R S p*t) : π∈(⊥:Ideal S).jacobson := by
  apply (Ideal.isRadical_jacobson (⊥:Ideal S))
  refine ⟨n,?_⟩
  rw [e]
  apply Ideal.mul_mem_right
  apply Ideal.mem_sInf.mpr
  rintro M ⟨_,hm⟩
  haveI : M.IsMaximal := hm
  have hmR := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R:=R) M
  exact (Ideal.mem_sInf.mp hp) ⟨bot_le,hmR⟩

/-- A principal ideal in the Jacobson radical with field residue is the
unique maximal ideal. The noetherian local criterion then gives a DVR. -/
theorem dvr_of_scalar_residue {S k : Type*} [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [Field k] (π:S) (hne:π≠0) (hj:π∈(⊥:Ideal S).jacobson)
    (f:k→+*(S ⧸ Ideal.span ({π}:Set S))) (hf:Function.Surjective f) :
    IsDiscreteValuationRing S := by
  let I := Ideal.span ({π}:Set S)
  have leJ : I≤(⊥:Ideal S).jacobson := (Ideal.span_singleton_le_iff_mem _).mpr hj
  have hproper : I≠⊤ := by
    intro H
    have E := top_le_iff.mp (H ▸ leJ)
    exact bot_ne_top (Ideal.jacobson_eq_top_iff.mp E)
  haveI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  have hI : I.IsMaximal := by
    apply Ideal.Quotient.maximal_of_isField
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    obtain ⟨a,rfl⟩ := hf x
    have ha : a≠0 := fun e=>hx (e ▸ map_zero f)
    refine ⟨f a⁻¹,?_⟩
    rw [←map_mul,mul_inv_cancel₀ ha,map_one]
  haveI : IsLocalRing S := IsLocalRing.of_unique_max_ideal ⟨I,hI,by
    intro M hm
    have hπ := (Ideal.mem_sInf.mp hj) ⟨bot_le,hm⟩
    exact (hI.eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hπ)).symm⟩
  have eq : IsLocalRing.maximalIdeal S=I := (IsLocalRing.eq_maximalIdeal hI).symm
  have hn : ¬IsField S := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr (by
    rw [eq]
    exact fun h=>hne (Ideal.span_singleton_eq_bot.mp h))
  apply ((IsDiscreteValuationRing.TFAE S hn).out 0 4).mpr
  change (IsLocalRing.maximalIdeal S).IsPrincipal
  rw [eq]
  infer_instance

/-- Every intermediate order has the original fraction field. -/
theorem intermediate_fraction_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (S : Subalgebra R F) : IsFractionRing S F := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (A:=R) x
  exact ⟨algebraMap R S a,algebraMap R S b,h.symm⟩

#print axioms adjoin_residue_scalar
#print axioms integral_jacobson_power
#print axioms dvr_of_scalar_residue
#print axioms intermediate_fraction_field
end
end BealCM.FiveFibre.Normalization
