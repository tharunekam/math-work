import W863DeformedSupport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Continuous domination induces a split injection on the ordinary rational
singular homology functor in each degree. This is used with an explicit
finite vertex model of the compact projective set. -/

namespace W863HomologyDomination

open CategoryTheory W863SingularChains W863SingularClasses

variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K]

noncomputable def induced {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (j : ℕ) (f : C(A,B)) : rationalHomology j A →ₗ[ℚ] rationalHomology j B :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients).map
    (TopCat.ofHom f)).hom

theorem leftInverse (j : ℕ) (f : C(X,K)) (g : C(K,X))
    (H : ContinuousMap.Homotopic (ContinuousMap.id X) (g.comp f)) :
    Function.LeftInverse (induced j g) (induced j f) := by
  obtain ⟨h⟩ := H
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients
  have ht : TopCat.Homotopy (𝟙 (TopCat.of X)) (TopCat.ofHom f ≫ TopCat.ofHom g) := h
  have eqn : F.map (𝟙 (TopCat.of X)) = F.map (TopCat.ofHom f ≫ TopCat.ofHom g) :=
    ht.congr_homologyMap_singularChainComplexFunctor coefficients j
  rw [F.map_id, F.map_comp] at eqn
  intro z
  exact (ConcreteCategory.congr_hom eqn z).symm

theorem finite_of_domination (j : ℕ) (f : C(X,K)) (g : C(K,X))
    (H : ContinuousMap.Homotopic (ContinuousMap.id X) (g.comp f))
    [FiniteDimensional ℚ (rationalHomology j K)] :
    FiniteDimensional ℚ (rationalHomology j X) :=
  FiniteDimensional.of_injective (induced j f) (leftInverse j f g H).injective

end W863HomologyDomination
