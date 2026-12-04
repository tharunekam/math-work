module

public import ArithmeticCoefficientFibers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

/-- Closed points of a quotient are exactly the closed points containing its defining ideal. -/
noncomputable def quotientClosedPointsEquiv (A : Type*) [CommRing A] (I : Ideal A) :
    MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // I ≤ m.asIdeal} where
  toFun M :=
    ⟨⟨M.asIdeal.comap (Ideal.Quotient.mk I),
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩, by
      intro x hx
      change Ideal.Quotient.mk I x ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.asIdeal.zero_mem⟩
  invFun m :=
    ⟨m.1.asIdeal.map (Ideal.Quotient.mk I),
      Ideal.IsMaximal.map_of_surjective_of_ker_le
        (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by simpa only [Ideal.mk_ker] using m.2)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective M.asIdeal
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact Ideal.comap_map_mk m.2

/-- The residue-field identification across a quotient retains the coefficient quotient algebra. -/
noncomputable def quotientResidueAlgEquiv (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (p : Ideal R) (m : Ideal A)
    (h : p ≤ m.comap (algebraMap R A)) :
    let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
    ((A ⧸ p.map (algebraMap R A)) ⧸
      m.map (Ideal.Quotient.mk (p.map (algebraMap R A)))) ≃ₐ[R ⧸ p] (A ⧸ m) := by
  let : Algebra (R ⧸ p) (A ⧸ m) := Ideal.Quotient.algebraQuotientOfLEComap h
  refine
    { __ := (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_le_iff_le_comap.mpr h))
      commutes' := ?_ }
  rintro ⟨r⟩
  rfl

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- The finite-field fiber ring over the actual coefficient prime. -/
abbrev coefficientQuotientRing (p : HeightOneSpectrum (RingOfIntegers K)) :=
  A ⧸ p.asIdeal.map (algebraMap (RingOfIntegers K) A)

omit [NumberField K] in
theorem coefficientQuotientRing_finiteType (p : HeightOneSpectrum (RingOfIntegers K)) :
    Algebra.FiniteType (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p) := by
  let : Algebra.FiniteType (RingOfIntegers K) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (RingOfIntegers K) A
  exact Algebra.FiniteType.of_restrictScalars_finiteType (RingOfIntegers K)
    (RingOfIntegers K ⧸ p.asIdeal) (coefficientQuotientRing K A p)

theorem coefficientPrime_eq_iff_map_le (p : HeightOneSpectrum (RingOfIntegers K))
    (m : MaximalSpectrum A) :
    coefficientPrime K A m = p ↔
      p.asIdeal.map (algebraMap (RingOfIntegers K) A) ≤ m.asIdeal := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    change p.asIdeal ≤ (coefficientPrime K A m).asIdeal
    rw [h]
  · intro h
    apply HeightOneSpectrum.ext
    exact (p.isMaximal.eq_of_le (coefficientPrime K A m).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

abbrev CoefficientPrimeFiber (p : HeightOneSpectrum (RingOfIntegers K)) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p}

/-- The actual quotient spectrum coincides with the arithmetic coefficient-prime fiber. -/
noncomputable def coefficientQuotientEquiv (p : HeightOneSpectrum (RingOfIntegers K)) :
    MaximalSpectrum (coefficientQuotientRing K A p) ≃ CoefficientPrimeFiber K A p :=
  (quotientClosedPointsEquiv A (p.asIdeal.map (algebraMap (RingOfIntegers K) A))).trans
    { toFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mpr m.2⟩
      invFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mp m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
theorem coefficientQuotientEquiv_asIdeal (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    (coefficientQuotientEquiv K A p M).1.asIdeal =
      M.asIdeal.comap (Ideal.Quotient.mk (p.asIdeal.map (algebraMap (RingOfIntegers K) A))) :=
  rfl

/-- The coefficient residue algebra at a point in a fixed prime fiber. -/
noncomputable abbrev coefficientPrimeFiberResidueAlgebra
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The quotient-spectrum equivalence preserves the full residue algebra over O_K/p. -/
noncomputable def coefficientQuotientResidueEquiv
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    ((coefficientQuotientRing K A p) ⧸
      ((coefficientQuotientEquiv K A p).symm m).asIdeal) ≃ₐ[RingOfIntegers K ⧸ p.asIdeal]
        (A ⧸ m.1.asIdeal) :=
  quotientResidueAlgEquiv (RingOfIntegers K) A p.asIdeal m.1.asIdeal
    (Ideal.map_le_iff_le_comap.mp ((coefficientPrime_eq_iff_map_le K A p m.1).mp m.2))

/-- The relative degree calculated directly in the finite-field fiber ring. -/
noncomputable def coefficientQuotientResidueDegree
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) : ℕ :=
  Module.finrank (RingOfIntegers K ⧸ p.asIdeal)
    ((coefficientQuotientRing K A p) ⧸ M.asIdeal)

theorem coefficientPrimeFiber_finrank (p : HeightOneSpectrum (RingOfIntegers K))
    (m : CoefficientPrimeFiber K A p) :
    let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
      coefficientPrimeFiberResidueAlgebra K A p m
    Module.finrank (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) =
      residueDegree K A m.1 := by
  rcases m with ⟨m, hm⟩
  subst p
  rfl

theorem coefficientQuotientResidueDegree_symm
    (p : HeightOneSpectrum (RingOfIntegers K)) (m : CoefficientPrimeFiber K A p) :
    coefficientQuotientResidueDegree K A p ((coefficientQuotientEquiv K A p).symm m) =
      residueDegree K A m.1 := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal) (A ⧸ m.1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p m
  exact (coefficientQuotientResidueEquiv K A p m).toLinearEquiv.finrank_eq.trans
    (coefficientPrimeFiber_finrank K A p m)

theorem coefficientQuotientResidueDegree_eq
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    coefficientQuotientResidueDegree K A p M =
      residueDegree K A (coefficientQuotientEquiv K A p M).1 := by
  simpa only [Equiv.symm_apply_apply] using
    coefficientQuotientResidueDegree_symm K A p (coefficientQuotientEquiv K A p M)

theorem coefficientQuotientResidueDegree_pos
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    0 < coefficientQuotientResidueDegree K A p M := by
  rw [coefficientQuotientResidueDegree_eq]
  exact residueDegree_pos K A _

theorem coefficientQuotientResidue_card
    (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    Nat.card ((coefficientQuotientRing K A p) ⧸ M.asIdeal) =
      Nat.card (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ p.asIdeal)
    (A ⧸ (coefficientQuotientEquiv K A p M).1.asIdeal) :=
    coefficientPrimeFiberResidueAlgebra K A p (coefficientQuotientEquiv K A p M)
  simpa only [Equiv.symm_apply_apply] using
    Nat.card_congr (coefficientQuotientResidueEquiv K A p
      (coefficientQuotientEquiv K A p M)).toEquiv

abbrev CoefficientQuotientDegreeFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {M : MaximalSpectrum (coefficientQuotientRing K A p) //
    coefficientQuotientResidueDegree K A p M = n}

/-- Degree-n closed points of the finite-field quotient are the actual arithmetic (p,n) fiber. -/
noncomputable def coefficientDegreeFiberEquiv (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    CoefficientQuotientDegreeFiber K A p n ≃ ClosedPointFiber K A p n where
  toFun M :=
    ⟨(coefficientQuotientEquiv K A p M.1).1,
      (coefficientQuotientEquiv K A p M.1).2,
      (coefficientQuotientResidueDegree_eq K A p M.1).symm.trans M.2⟩
  invFun m :=
    ⟨(coefficientQuotientEquiv K A p).symm ⟨m.1, m.2.1⟩,
      (coefficientQuotientResidueDegree_symm K A p ⟨m.1, m.2.1⟩).trans m.2.2⟩
  left_inv M := by
    apply Subtype.ext
    exact (coefficientQuotientEquiv K A p).symm_apply_apply M.1
  right_inv m := by
    apply Subtype.ext
    exact congrArg (fun x : CoefficientPrimeFiber K A p => x.1)
      ((coefficientQuotientEquiv K A p).apply_symm_apply ⟨m.1, m.2.1⟩)

theorem coefficientDegreeFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Nat.card (CoefficientQuotientDegreeFiber K A p n) =
      Nat.card (ClosedPointFiber K A p n) :=
  Nat.card_congr (coefficientDegreeFiberEquiv K A p n)

theorem coefficientDegreeFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (CoefficientQuotientDegreeFiber K A p n) := by
  let : Finite (ClosedPointFiber K A p n) := closedPointFiber_finite K A p n
  exact Finite.of_injective (coefficientDegreeFiberEquiv K A p n)
    (coefficientDegreeFiberEquiv K A p n).injective

/-- Reindexing first by coefficient prime and then by residue degree. -/
noncomputable def coefficientQuotientFiberSigmaEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight fun n =>
    coefficientDegreeFiberEquiv K A p n).trans (closedPointFiberEquiv K A)

/-- The same arithmetic closed points can be indexed first by degree and then by prime. -/
noncomputable def coefficientQuotientDegreeSigmaEquiv :
    (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃ MaximalSpectrum A :=
  (show (Σ n : ℕ, Σ p : HeightOneSpectrum (RingOfIntegers K),
      CoefficientQuotientDegreeFiber K A p n) ≃
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ,
      CoefficientQuotientDegreeFiber K A p n) from
    { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := by rintro ⟨n, p, M⟩; rfl
      right_inv := by rintro ⟨p, n, M⟩; rfl }).trans
    (coefficientQuotientFiberSigmaEquiv K A)

end ProfiniteDomain.ArithmeticCoefficientFibers
