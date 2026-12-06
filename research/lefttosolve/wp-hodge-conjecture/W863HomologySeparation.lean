import W863AlgebraicClasses
import W863HomologyImage
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A simultaneous rational obstruction in ordinary singular homology, for all algebraic
supports of bounded dimension in the registered projective variety. -/

namespace W863HomologySeparation

open CategoryTheory
open OMA.S_wp_hodge_conjecture W863AlgebraicClasses W863HomologyImage
open W863SingularClasses W863SingularInclusion

/-- The singular homology image of a smaller support is contained in the image of a larger one. -/
theorem image_mono {E : Type} [TopologicalSpace E] {A B X : Set E}
    (j : ℕ) (hAX : A ⊆ X) (hAB : A ⊆ B) (hBX : B ⊆ X) :
    LinearMap.range (homologyInclusion j hAX).hom ≤ LinearMap.range (homologyInclusion j hBX).hom := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
    W863SingularChains.coefficients
  have inc : inclusion hAX = inclusion hAB ≫ inclusion hBX :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hmap : homologyInclusion j hAX = homologyInclusion j hAB ≫ homologyInclusion j hBX := by
    change F.map (inclusion hAX) = F.map (inclusion hAB) ≫ F.map (inclusion hBX)
    rw [inc, F.map_comp]
  rintro q ⟨u, rfl⟩
  exact ⟨homologyInclusion j hAB u, (ConcreteCategory.congr_hom hmap u).symm⟩

/-- Ordinary singular homology classes carried by one admissible support. -/
noncomputable def carried {n : ℕ} (k : ℕ) (X : Set (HSpace n)) :
    Submodule ℚ (rationalHomology (2 * k) X) where
  carrier := {q | ∃ Y : AdmissibleSupport k X,
    q ∈ LinearMap.range (homologyInclusion (2 * k) Y.property.1).hom}
  zero_mem' := by
    obtain ⟨Y, hYX, hs, _⟩ := (mem_algebraicClasses k X 0).mp (algebraicClasses k X).zero_mem
    exact ⟨⟨Y, hYX, hs⟩, (LinearMap.range (homologyInclusion (2 * k) hYX).hom).zero_mem⟩
  add_mem' := by
    rintro a b ⟨A, ha⟩ ⟨B, hb⟩
    let U : AdmissibleSupport k X := ⟨A.val ∪ B.val, Set.union_subset A.property.1 B.property.1,
      W863CertifiedSupports.smallSupport_union A.property.2 B.property.2⟩
    refine ⟨U, (LinearMap.range (homologyInclusion (2 * k) U.property.1).hom).add_mem ?_ ?_⟩
    · exact image_mono _ A.property.1 Set.subset_union_left U.property.1 ha
    · exact image_mono _ B.property.1 Set.subset_union_right U.property.1 hb
  smul_mem' := by
    rintro r q ⟨Y, hq⟩
    exact ⟨Y, (LinearMap.range (homologyInclusion (2 * k) Y.property.1).hom).smul_mem r hq⟩

theorem mem_carried {n : ℕ} (k : ℕ) (X : Set (HSpace n)) (q : rationalHomology (2 * k) X) :
    q ∈ carried k X ↔ ∃ (Y : Set (HSpace n)) (h : Y ⊆ X), SmallSupport n k Y ∧
      q ∈ LinearMap.range (homologyInclusion (2 * k) h).hom := by
  constructor
  · rintro ⟨Y, hq⟩
    exact ⟨Y.val, Y.property.1, Y.property.2, hq⟩
  · rintro ⟨Y, h, hs, hq⟩
    exact ⟨⟨Y, h, hs⟩, hq⟩

/-- One linear functional suffices for every admissible support at the same time. -/
theorem not_mem_carried_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n)) (q : rationalHomology (2 * k) X) :
    q ∉ carried k X ↔ ∃ L : rationalHomology (2 * k) X →ₗ[ℚ] ℚ, L q = 1 ∧
      ∀ Y : Set (HSpace n), ∀ h : Y ⊆ X, SmallSupport n k Y →
        ∀ y : rationalHomology (2 * k) Y, L (homologyInclusion (2 * k) h y) = 0 := by
  constructor
  · intro outside
    obtain ⟨g, hn, hk⟩ := Submodule.exists_le_ker_of_notMem outside
    let L := (g q)⁻¹ • g
    have scale (z : rationalHomology (2 * k) X) : L z = (g q)⁻¹ * g z := rfl
    refine ⟨L, (scale q).trans (inv_mul_cancel₀ hn), ?_⟩
    intro Y h hs y
    have mem : homologyInclusion (2 * k) h y ∈ carried k X :=
      (mem_carried k X _).mpr ⟨Y, h, hs, y, rfl⟩
    have zero : g (homologyInclusion (2 * k) h y) = 0 := hk mem
    rw [scale, zero, mul_zero]
  · rintro ⟨L, detect, kills⟩ hq
    obtain ⟨Y, h, hs, y, eq⟩ := (mem_carried k X q).mp hq
    have zero := kills Y h hs y
    change homologyInclusion (2 * k) h y = q at eq
    rw [eq, detect] at zero
    exact one_ne_zero zero

/-- The obstruction is normalized on the ordinary homology class of the given registered cycle. -/
theorem no_geometric_representative_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) (hc : ChainIn X c) (hz : IsCycle c) :
    (¬ ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ L : rationalHomology (2 * k) X →ₗ[ℚ] ℚ, L (supportedClass (2 * k) X c hc hz) = 1 ∧
      ∀ Y : Set (HSpace n), ∀ h : Y ⊆ X, SmallSupport n k Y →
        ∀ y : rationalHomology (2 * k) Y, L (homologyInclusion (2 * k) h y) = 0 := by
  have h := (target_conclusion_iff_image k X c hc hz).trans
    (mem_carried k X (supportedClass (2 * k) X c hc hz)).symm
  exact (not_congr h).trans (not_mem_carried_iff k X _)

end W863HomologySeparation
