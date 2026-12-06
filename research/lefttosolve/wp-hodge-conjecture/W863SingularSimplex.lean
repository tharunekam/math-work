import OMAStatements.S_wp_hodge_conjecture
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

theorem face_simplexEquiv_symm {n : ℕ} (s : Simplex (n + 1) E) (i : Fin (n + 2)) :
    (singularSet E).δ i ((simplexEquiv (n + 1) E).symm s) =
      (simplexEquiv n E).symm (simplexFace s i) := by
  apply (simplexEquiv n E).injective
  simp only [simplexEquiv_face, Equiv.apply_symm_apply]

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q

/-- Alternating rational face map in the finitely supported model on Mathlib's simplices. -/
noncomputable def singularBoundary (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex (n + 1) E →₀ ℚ) →ₗ[ℚ] (SingularSimplex n E →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ i : Fin (n + 2), Finsupp.single ((singularSet E).δ i s) ((-1 : ℚ) ^ i.val)

/-- The coefficient and orientation conventions agree on every chain. -/
theorem boundary_commutes (n : ℕ) :
    (chainEquiv n E).toLinearMap.comp (singularBoundary n E) =
      (boundary n).comp (chainEquiv (n + 1) E).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s q
  change chainEquiv n E (singularBoundary n E (Finsupp.single s q)) =
    boundary n (chainEquiv (n + 1) E (Finsupp.single s q))
  rw [chainEquiv_single, singularBoundary, Finsupp.linearCombination_single, boundary,
    Finsupp.linearCombination_single, map_smul, map_sum]
  simp only [chainEquiv_single, simplexEquiv_face]

/-- Mathlib's actual categorical differential, written with the registered simplex faces. -/
theorem generator_d {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    (R : C) {n : ℕ} (s : Simplex (n + 1) E) :
    (singularSet E).ιChainComplex ((simplexEquiv (n + 1) E).symm s) ≫
        ((singularSet E).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (singularSet E).ιChainComplex ((simplexEquiv n E).symm (simplexFace s i)) := by
  simpa only [face_simplexEquiv_symm] using
    (singularSet E).ιChainComplex_d R ((simplexEquiv (n + 1) E).symm s)

end W863SingularSimplex
