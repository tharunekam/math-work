import OMAStatements.S_mo_361229

namespace ProfiniteDomain.ClosedPointDegree

/-- The residue extension degree of an actual closed point over the given field. -/
noncomputable def degree (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (m : MaximalSpectrum A) : ℕ :=
  Module.finrank k (A ⧸ m.1)

theorem degree_pos (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : MaximalSpectrum A) : 0 < degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  exact Module.finrank_pos

theorem residue_card_eq (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.1) = Nat.card k ^ degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  letI : Finite (A ⧸ m.1) := Module.finite_of_finite k
  exact Module.natCard_eq_pow_finrank

/-- Finite type gives a finite set of maps into every finite coefficient algebra. -/
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

/-- Closed points of a fixed residue degree inject into points over an extension
of that degree. No choice of embeddings changes the recovered closed kernel. -/
theorem card_degree_le_points (k A K : Type*) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K]
    (n : ℕ) (hK : Module.finrank k K = n) :
    Finite {m : MaximalSpectrum A // degree k A m = n} ∧
      Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ Nat.card (A →ₐ[k] K) := by
  classical
  letI : Finite (A →ₐ[k] K) := finite_algHom k A K
  let point := {m : MaximalSpectrum A // degree k A m = n}
  have chooseHom (m : point) : Nonempty ((A ⧸ m.1.1) →ₐ[k] K) := by
    letI := Ideal.Quotient.field m.1.1
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    change degree k A m.1 ∣ Module.finrank k K
    rw [m.2, hK]
  let f (m : point) : A →ₐ[k] K :=
    (Classical.choice (chooseHom m)).comp (Ideal.Quotient.mkₐ k m.1.1)
  have hker (m : point) : RingHom.ker (f m).toRingHom = m.1.1 := by
    letI := Ideal.Quotient.field m.1.1
    exact (RingHom.ker_comp_of_injective _
      (Classical.choice (chooseHom m)).injective).trans Ideal.mk_ker
  have hi : Function.Injective f := by
    intro m l he
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (hker m).symm.trans
      ((congrArg (fun h : A →ₐ[k] K => RingHom.ker h.toRingHom) he).trans (hker l))
  exact ⟨Finite.of_injective f hi, Nat.card_le_card_of_injective f hi⟩

/-- A point over the coefficient field is surjective. -/
theorem base_point_surjective (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) : Function.Surjective f :=
  fun x => ⟨algebraMap k A x, f.commutes x⟩

/-- Kernels distinguish maps into the coefficient field itself. -/
theorem base_point_kernel_injective (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Function.Injective (fun f : A →ₐ[k] k => RingHom.ker f.toRingHom) := by
  intro f g he
  change RingHom.ker f.toRingHom = RingHom.ker g.toRingHom at he
  apply AlgHom.ext
  intro a
  have hm : a - algebraMap k A (f a) ∈ RingHom.ker f.toRingHom := by
    change f (a - algebraMap k A (f a)) = 0
    simp only [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at hm
  change g (a - algebraMap k A (f a)) = 0 at hm
  simp only [map_sub, g.commutes, Algebra.algebraMap_self_apply] at hm
  exact (sub_eq_zero.mp hm).symm

/-- Degree-one closed points are exactly rational points, with multiplicity one. -/
noncomputable def degreeOneEquiv (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] :
    (A →ₐ[k] k) ≃ {m : MaximalSpectrum A // degree k A m = 1} := by
  classical
  let kernelPoint (f : A →ₐ[k] k) : MaximalSpectrum A :=
    ⟨RingHom.ker f.toRingHom,
      RingHom.ker_isMaximal_of_surjective f.toRingHom (base_point_surjective k A f)⟩
  have hk (f : A →ₐ[k] k) : degree k A (kernelPoint f) = 1 := by
    change Module.finrank k (A ⧸ RingHom.ker f.toRingHom) = 1
    let e : (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] k :=
      Ideal.quotientKerAlgEquivOfSurjective (base_point_surjective k A f)
    simpa only [Module.finrank_self] using e.toLinearEquiv.finrank_eq
  let toPoint (f : A →ₐ[k] k) := (⟨kernelPoint f, hk f⟩ :
    {m : MaximalSpectrum A // degree k A m = 1})
  apply Equiv.ofBijective toPoint
  constructor
  · intro f g he
    apply base_point_kernel_injective k A
    exact congrArg (fun m : {m : MaximalSpectrum A // degree k A m = 1} => m.1.1) he
  · intro m
    letI := Ideal.Quotient.field m.1.1
    have hh : Nonempty ((A ⧸ m.1.1) →ₐ[k] k) := by
      apply FiniteField.nonempty_algHom_of_finrank_dvd
      change degree k A m.1 ∣ Module.finrank k k
      rw [m.2, Module.finrank_self]
    let g := Classical.choice hh
    let f := g.comp (Ideal.Quotient.mkₐ k m.1.1)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (RingHom.ker_comp_of_injective _ g.injective).trans Ideal.mk_ker

theorem card_degree_one (k A : Type*) [Field k] [Finite k] [CommRing A] [Algebra k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 1} = Nat.card (A →ₐ[k] k) :=
  Nat.card_congr (degreeOneEquiv k A).symm

end ProfiniteDomain.ClosedPointDegree

#print axioms ProfiniteDomain.ClosedPointDegree.degree_pos
#print axioms ProfiniteDomain.ClosedPointDegree.residue_card_eq
#print axioms ProfiniteDomain.ClosedPointDegree.finite_algHom
#print axioms ProfiniteDomain.ClosedPointDegree.card_degree_le_points
#print axioms ProfiniteDomain.ClosedPointDegree.base_point_surjective
#print axioms ProfiniteDomain.ClosedPointDegree.base_point_kernel_injective
#print axioms ProfiniteDomain.ClosedPointDegree.degreeOneEquiv
#print axioms ProfiniteDomain.ClosedPointDegree.card_degree_one
