import FiveRegisteredNormalizedOrder
import FiveCompleteFiniteOrder

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A quotient identified with the prime field is the actual residue
field of the local coefficient order. -/
theorem ideal_eq_maximal_of_prime_residue {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (e : ZMod 5 ≃+* (R ⧸ I)) :
    I = IsLocalRing.maximalIdeal R := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have field : IsField (R ⧸ I) := by
    refine ⟨⟨e 0, e 1, e.injective.ne zero_ne_one⟩, mul_comm, ?_⟩
    intro y hy
    obtain ⟨a, rfl⟩ := e.surjective y
    have nonzero : a ≠ 0 := fun h => hy (h ▸ map_zero e)
    refine ⟨e a⁻¹, ?_⟩
    rw [← map_mul, mul_inv_cancel₀ nonzero, map_one]
  exact IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField I field)

/-- Adic completeness and the prime-field identification transfer to
the intrinsic maximal ideal of the same local order. -/
theorem complete_at_maximal_of_prime_residue {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) [IsAdicComplete I R] (e : ZMod 5 ≃+* (R ⧸ I)) :
    IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
      Nonempty ((R ⧸ IsLocalRing.maximalIdeal R) ≃+* ZMod 5) := by
  have equation := ideal_eq_maximal_of_prime_residue I e
  constructor
  · rw [← equation]
    infer_instance
  · rw [← equation]
    exact ⟨e.symm⟩

/-- If the residue of a local ring is precisely the prime field, every
ring automorphism acts trivially on that residue. -/
theorem residue_fixed_of_prime_field {R : Type*} [CommRing R] [IsLocalRing R]
    (I:Ideal R) (e:ZMod 5≃+*(R ⧸ I)) (σ:R≃+*R) (x:R) :
    Ideal.Quotient.mk I (σ x)=Ideal.Quotient.mk I x := by
  let q:=Ideal.Quotient.mk I
  have hI := ideal_eq_maximal_of_prime_residue I e
  obtain ⟨b,hb⟩ := e.surjective (q x)
  have eq : q x=q (b.val:R) := by
    rw [←hb,map_natCast,←map_natCast e b.val,ZMod.natCast_zmod_val]
  have hx : x-(b.val:R)∈I := Ideal.Quotient.eq.mp eq
  have σx : σ (x-(b.val:R))∈I := by
    rw [hI] at hx ⊢
    change ¬IsUnit (σ (x-(b.val:R)))
    intro h
    exact hx (by simpa using h.map σ.symm.toRingHom)
  have qσ : q (σ x)=q (b.val:R) := Ideal.Quotient.eq.mpr
    (by simpa only [map_sub,map_natCast] using σx)
  exact qσ.trans eq.symm

#print axioms ideal_eq_maximal_of_prime_residue
#print axioms complete_at_maximal_of_prime_residue
#print axioms residue_fixed_of_prime_field
end
end BealCM.FiveFibre.Normalization

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The explicit five-adic normalization is complete at π, its residue is
F₅ and every continued inertia symmetry fixes the entire residue field. -/
theorem registered_complete_inertial_order (y:ℤ) (hc:y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    let f := algebraMap A F
    let π := (f (betaB a-constant a a))^2/(f (eta a))^3
    let S := Algebra.adjoin A ({π}:Set F)
    let s:S := ⟨π,Algebra.subset_adjoin rfl⟩
    let I := Ideal.span ({s}:Set S)
    IsAdicComplete I S ∧ Nonempty (ZMod 5≃+*(S ⧸ I)) ∧
      (∀σ:S≃+*S,∀x:S,Ideal.Quotient.mk I (σ x)=Ideal.Quotient.mk I x) := by
  let a := -12*(y:ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  let f := algebraMap A F
  let π := (f (betaB a-constant a a))^2/(f (eta a))^3
  let S := Algebra.adjoin A ({π}:Set F)
  let s:S := ⟨π,Algebra.subset_adjoin rfl⟩
  let I := Ideal.span ({s}:Set S)
  obtain ⟨hD,_,hfin,ha,⟨equiv⟩⟩ := registered_normalization_data y hc
  haveI : IsDiscreteValuationRing S := hD
  haveI : Module.Finite A S := hfin
  haveI : IsNoetherianRing A := binary_noetherian a
  haveI := binary_complete a
  let P := Ideal.span ({5}:Set A)
  have c : IsAdicComplete P S := Normalization.complete_finite_module P
  have c' := (IsAdicComplete.map_algebraMap_iff (I:=P) (S:=S) (M:=S)).2 c
  have eq : I^40=Ideal.span ({5}:Set S) := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr ha.symm
  haveI : IsAdicComplete (I^40) S := by
    rw [eq]
    simpa [P,Ideal.map_span,Set.image_singleton] using c'
  exact ⟨Normalization.complete_of_power I 40 (by decide),⟨equiv⟩,
    Normalization.residue_fixed_of_prime_field I equiv⟩

#print axioms registered_complete_inertial_order
end
end BealCM.FiveFibre.IntegralTower
