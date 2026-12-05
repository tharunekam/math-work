import OMAStatements.S_mo_361229

namespace ProfiniteDomain.Spreading

open Polynomial

/-- If the image of an affine model contains the integral constants and field
generators, it has the specified fraction field. -/
theorem fraction_ring_of_generators_in_range
    (O k A K : Type*) [CommRing O] [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra O k] [IsFractionRing O k] [Algebra k K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K))
    (hc : ∀ a : O, algebraMap k K (algebraMap O k a) ∈ Set.range (algebraMap A K))
    (s : Set K) (hs : s ⊆ Set.range (algebraMap A K)) (hgen : IntermediateField.adjoin k s = ⊤) :
    IsFractionRing A K := by
  let f : FractionRing A →+* K := IsFractionRing.lift hinj
  have hmem {x : K} (hx : x ∈ Set.range (algebraMap A K)) : x ∈ f.fieldRange := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨algebraMap A (FractionRing A) a, IsFractionRing.lift_algebraMap hinj a⟩
  have hbase (c : k) : algebraMap k K c ∈ f.fieldRange := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O c
    rw [map_div₀]
    exact f.fieldRange.div_mem (hmem (hc a)) (hmem (hc b))
  let L : IntermediateField k K := f.fieldRange.toIntermediateField hbase
  have hle : IntermediateField.adjoin k s ≤ L := IntermediateField.adjoin_le_iff.mpr fun _ hx => hmem (hs hx)
  have hsurj (x : K) : ∃ w, f w = x := hle (hgen ▸ IntermediateField.mem_top)
  letI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hinj
  apply IsFractionRing.of_field A K
  intro x
  obtain ⟨w,rfl⟩ := hsurj x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A w
  refine ⟨a,b,?_⟩
  simp [f]

/-- A monic integral lift of a primitive equation defines an affine domain
whose fraction field is the original function field. -/
theorem fraction_field_of_primitive_monic_lift
    (O k K : Type*) [CommRing O] [IsDomain O] [Field k] [Field K]
    [Algebra O k] [IsFractionRing O k] [Algebra k K] {ι : Type*}
    (t : ι → K) (y : K) (Q : Polynomial (MvPolynomial ι O)) (hQ : Q.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t : MvPolynomial ι k →ₐ[k] K).toRingHom y f = 0 ↔
      Q.map (MvPolynomial.map (algebraMap O k)) ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤) :
    let A := Polynomial (MvPolynomial ι O) ⧸ Ideal.span {Q}
    IsDomain A ∧ ∃ α : Algebra A K, @IsFractionRing A _ K _ α := by
  classical
  let φ := MvPolynomial.map (σ := ι) (algebraMap O k)
  let g := (Polynomial.eval₂RingHom (MvPolynomial.aeval t : MvPolynomial ι k →ₐ[k] K).toRingHom y).comp
    (Polynomial.mapRingHom φ)
  let I := Ideal.span {Q}
  let A := Polynomial (MvPolynomial ι O) ⧸ I
  have hg (f : Polynomial (MvPolynomial ι O)) : g f = 0 ↔ f ∈ I := by
    change eval₂ _ y (f.map φ) = 0 ↔ f ∈ Ideal.span {Q}
    rw [hker, Ideal.mem_span_singleton]
    exact Polynomial.map_dvd_map φ (MvPolynomial.map_injective _ (IsFractionRing.injective O k)) hQ
  let j : A →+* K := Ideal.Quotient.lift I g fun f hf => (hg f).mpr hf
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hg f).mp ha)
  letI : IsDomain A := Function.Injective.isDomain j hj
  letI : Algebra A K := j.toAlgebra
  refine ⟨inferInstance, j.toAlgebra, fraction_ring_of_generators_in_range O k A K hj ?_
    (Set.range t ∪ {y}) ?_ hgen⟩
  · intro a
    refine ⟨Ideal.Quotient.mk I (C (MvPolynomial.C a)), ?_⟩
    change g (C (MvPolynomial.C a)) = _
    simp [g, φ]
  · rintro x (⟨i,rfl⟩ | hw)
    · refine ⟨Ideal.Quotient.mk I (C (MvPolynomial.X i)), ?_⟩
      change g (C (MvPolynomial.X i)) = _
      simp [g, φ]
    · obtain rfl : x = y := hw
      refine ⟨Ideal.Quotient.mk I X, ?_⟩
      change g X = _
      simp [g, φ]

end ProfiniteDomain.Spreading

#print axioms ProfiniteDomain.Spreading.fraction_ring_of_generators_in_range
#print axioms ProfiniteDomain.Spreading.fraction_field_of_primitive_monic_lift
