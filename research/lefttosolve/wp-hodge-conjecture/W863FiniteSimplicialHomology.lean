import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-! Finite-dimensionality of the actual simplicial homology object. Only
finiteness of the simplices in the chosen degree is needed. -/
namespace W863FiniteSimplicialHomology

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

universe u

/-- The degreewise coproduct is the free family of copies of the coefficient
module indexed by the actual simplices, including degenerate ones. -/
noncomputable def degreeIso (K : SSet.{u}) (V : Type u) [AddCommGroup V] [Module ℚ V] (j : ℕ) :
    (K.chainComplex (ModuleCat.of ℚ V)).X j ≅ ModuleCat.of ℚ (K.obj (op ⦋j⦌) →₀ V) :=
  (K.isColimitChainComplexXCofan (ModuleCat.of ℚ V) j).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ V (K.obj (op ⦋j⦌)))

theorem degree_finite (K : SSet.{u}) (V : Type u) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (j : ℕ) [Finite (K.obj (op ⦋j⦌))] :
    FiniteDimensional ℚ ((K.chainComplex (ModuleCat.of ℚ V)).X j) :=
  FiniteDimensional.of_injective (degreeIso K V j).toLinearEquiv.toLinearMap
    (degreeIso K V j).toLinearEquiv.injective

/-- A finite-dimensional middle module suffices, regardless of the sizes of
the modules to its left and right. -/
theorem short_finite (S : ShortComplex (ModuleCat.{u} ℚ)) [middle : FiniteDimensional ℚ S.X₂] :
    FiniteDimensional ℚ S.homology := by
  let e : S.homology ≃ₗ[ℚ] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

theorem homology_of_degree (K : SSet.{u}) (V : Type u) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (j : ℕ) [Finite (K.obj (op ⦋j⦌))] :
    FiniteDimensional ℚ (K.homology (C := ModuleCat.{u} ℚ) (ModuleCat.of ℚ V) j) :=
  short_finite ((K.chainComplex (ModuleCat.of ℚ V)).sc j) (middle := degree_finite K V j)

/-- Rational simplicial homology of a finite simplicial set, with arbitrary
finite-dimensional rational coefficients in the simplicial set's universe. -/
theorem finite_simplicial (K : SSet.{u}) [K.Finite] (V : Type u) [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (j : ℕ) :
    FiniteDimensional ℚ (K.homology (C := ModuleCat.{u} ℚ) (ModuleCat.of ℚ V) j) :=
  homology_of_degree K V j

/-- The scalar-coefficient homology object in the universe of the registered
rational singular chain comparison. -/
theorem rational (K : SSet.{0}) [K.Finite] (j : ℕ) :
    FiniteDimensional ℚ (K.homology (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) j) :=
  finite_simplicial K ℚ j

end W863FiniteSimplicialHomology
