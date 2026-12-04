module

public import Mathlib
public import FiniteTypeDecomposition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

omit [NumberField K] in
/-- The contraction of a closed point to the coefficient ring is maximal. -/
theorem coefficientIdeal_isMaximal (m : MaximalSpectrum A) :
    (m.asIdeal.comap (algebraMap (RingOfIntegers K) A)).IsMaximal := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  let : Finite (RingOfIntegers K ⧸
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A)) :=
    Finite.of_injective
      (Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl)
      Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Every closed point has an actual nonzero coefficient prime. -/
noncomputable def coefficientPrime (m : MaximalSpectrum A) :
    HeightOneSpectrum (RingOfIntegers K) :=
  ⟨m.asIdeal.comap (algebraMap (RingOfIntegers K) A),
    (coefficientIdeal_isMaximal K A m).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (coefficientIdeal_isMaximal K A m)
      (RingOfIntegers.not_isField K)⟩

@[simp]
theorem coefficientPrime_asIdeal (m : MaximalSpectrum A) :
    (coefficientPrime K A m).asIdeal =
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A) := rfl

/-- The canonical embedding of the coefficient residue field into the closed residue field. -/
noncomputable def coefficientResidueMap (m : MaximalSpectrum A) :
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) →+* (A ⧸ m.asIdeal) :=
  Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl

theorem coefficientResidueMap_injective (m : MaximalSpectrum A) :
    Function.Injective (coefficientResidueMap K A m) :=
  Ideal.quotientMap_injective

@[simp]
theorem coefficientResidueMap_mk (m : MaximalSpectrum A) (x : RingOfIntegers K) :
    coefficientResidueMap K A m (Ideal.Quotient.mk (coefficientPrime K A m).asIdeal x) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (RingOfIntegers K) A x) := rfl

/-- The quotient algebra structure is the canonical one induced by the coefficient map. -/
noncomputable abbrev coefficientResidueAlgebra (m : MaximalSpectrum A) :
    Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal) :=
  Ideal.Quotient.algebraQuotientOfLEComap le_rfl

theorem coefficientResidueAlgebra_map (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    algebraMap (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) = coefficientResidueMap K A m := rfl

theorem coefficientResidue_finite (m : MaximalSpectrum A) :
    Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  exact Finite.of_injective (coefficientResidueMap K A m)
    (coefficientResidueMap_injective K A m)

/-- This is a finite extension with the actual quotient algebra structure. -/
theorem coefficientResidue_moduleFinite (m : MaximalSpectrum A) :
    let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
    Module.Finite (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
      (A ⧸ m.asIdeal) := by
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  infer_instance

/-- The relative residue degree over the coefficient prime. -/
noncomputable def residueDegree (m : MaximalSpectrum A) : ℕ :=
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)

theorem residueDegree_pos (m : MaximalSpectrum A) : 0 < residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let := Ideal.Quotient.field m.asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change 0 < Module.finrank
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.finrank_pos

/-- The absolute closed-point cardinal is the coefficient-prime norm to the relative degree. -/
theorem residue_card_eq_norm_pow (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.asIdeal) =
      Ideal.absNorm (coefficientPrime K A m).asIdeal ^ residueDegree K A m := by
  let := Ideal.Quotient.field (coefficientPrime K A m).asIdeal
  let : Algebra (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal)
    (A ⧸ m.asIdeal) := coefficientResidueAlgebra K A m
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  change Nat.card (A ⧸ m.asIdeal) =
    Nat.card (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) ^
      Module.finrank (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) (A ⧸ m.asIdeal)
  exact Module.natCard_eq_pow_finrank

/-- Closed points indexed by their actual coefficient prime and relative residue degree. -/
def ClosedPointFiber (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p ∧ residueDegree K A m = n}

theorem closedPointFiber_card (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ)
    (m : ClosedPointFiber K A p n) :
    Nat.card (A ⧸ m.1.asIdeal) = Ideal.absNorm p.asIdeal ^ n := by
  rw [residue_card_eq_norm_pow K A m.1, m.2.1, m.2.2]

theorem closedPointFiber_zero_isEmpty (p : HeightOneSpectrum (RingOfIntegers K)) :
    IsEmpty (ClosedPointFiber K A p 0) :=
  ⟨fun m => (Nat.ne_of_gt (residueDegree_pos K A m.1)) m.2.2⟩

theorem closedPointFiber_finite (p : HeightOneSpectrum (RingOfIntegers K)) (n : ℕ) :
    Finite (ClosedPointFiber K A p n) := by
  let : Finite {m : MaximalSpectrum A //
      Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    Decomposition.finite_closedPointsOfNorm A (Arithmetic.finite_closed_residue A)
      (Ideal.absNorm p.asIdeal ^ n)
  let f : ClosedPointFiber K A p n →
      {m : MaximalSpectrum A // Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} :=
    fun m => ⟨m.1, closedPointFiber_card K A p n m⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : {m : MaximalSpectrum A //
    Nat.card (A ⧸ m.asIdeal) = Ideal.absNorm p.asIdeal ^ n} => z.1) h

/-- A genuine reindexing of every closed point by coefficient prime and relative degree. -/
noncomputable def closedPointFiberEquiv :
    (Σ p : HeightOneSpectrum (RingOfIntegers K), Σ n : ℕ, ClosedPointFiber K A p n) ≃
      MaximalSpectrum A where
  toFun x := x.2.2.1
  invFun m := ⟨coefficientPrime K A m, residueDegree K A m, m, rfl, rfl⟩
  left_inv := by
    rintro ⟨p, n, m, hp, hn⟩
    cases hp
    cases hn
    rfl
  right_inv _ := rfl

end ProfiniteDomain.ArithmeticCoefficientFibers
