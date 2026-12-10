import W863ProjectiveRetraction
import Other.AlgebraicTopology.RetractFiniteHomology
import Other.AlgebraicTopology.SimplicialCochainDenominators

/-! Staged alternative to finite singular-chain templates.
Uses a genuine neighborhood retraction, not merely finite domination.
The new declarations require native checks at the pinned donor revision. -/
namespace W863IntegralRetract

open CategoryTheory OMA.S_wp_hodge_conjecture

/-- The registered smooth projective set has finitely generated integral
singular homology in every degree. -/
theorem integral_finite {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (j : ℕ) :
    Module.Finite ℤ
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homology j) := by
  letI : CompactSpace X :=
    isCompact_iff_compactSpace.mp (W863ProjectiveCompact.smoothProj_compact hX)
  obtain ⟨R, hR, fixed, U, hU, sub, into⟩ :=
    W863ProjectiveRetraction.exists_retraction hX
  let i : C(X, HSpace n) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Set.range i ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact sub x.property
  let r : C(U, X) :=
    ⟨fun x => ⟨R x.val, into x.property⟩,
      (hR.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : ∀ x, r ⟨i x, hi (Set.mem_range_self x)⟩ = x := by
    intro x
    apply Subtype.ext
    exact fixed x.val x.property
  exact AlgebraicTopology.Singular.module_finite_scalarHomology_of_retract i hU hi r hr j

/-- Every rational singular dual-cochain class admits an integral nonzero
multiple, on the registered topological space itself. This statement does
not identify the class with an intrinsic de Rham class. -/
theorem clear_denominators {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (j : ℕ)
    (α : (((forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℚ ℚ)).linearDualCochainComplex).homology j) :
    ∃ (m : ℤ) (β : (((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).linearDualCochainComplex).homology j),
      m ≠ 0 ∧ HomologicalComplex.homologyMap
        (SSet.linearDualCoefficientChange (Int.castRingHom ℚ) (TopCat.toSSet.obj (TopCat.of X))) j β = m • α := by
  letI := integral_finite hX j
  exact SSet.exists_integer_multiple_of_finite_homology
    (TopCat.toSSet.obj (TopCat.of X)) j α

end W863IntegralRetract
