import W863SegreHomologySupport
import W863TransformedCharts

/-! Every projective linear transform of a Segre product has a prescribed
small algebraic support carrying its entire rational homology in degree 2k.
The support is the transform of the original coordinate skeleton. -/

namespace W863TransformedSegre

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus W863SegreCycles
open W863SingularClasses W863SingularInclusion W863HomologyImage W863ProjectiveTransform

theorem all_classes (a b k : ℕ)
    (e : Coordinates (dim a b) ≃ₗ[ℂ] Coordinates (dim a b))
    (z : rationalHomology (2*k) (image e (variety a b))) :
    z ∈ LinearMap.range (homologyInclusion (2*k)
      (image_mono e (W863StandardSegre.support_subset a b k))).hom := by
  let hX := (W863SegreSmooth.smoothProj_product a b).1
  let hY := (W863StandardSegre.support_small a b k).1
  let sub := W863StandardSegre.support_subset a b k
  exact W863SegreHomologySupport.transport sub (image_mono e sub)
    (imageHomeo e hX) ⟨imageHomeo e hY, (imageHomeo e hY).continuous⟩
    (fun y => imageHomeo_natural e hY hX sub y) (2*k)
    (W863SegreHomologySupport.standard_range a b k) z

/-- This holds for every supported continuous cycle, even if it was not
originally smooth and its periods have not been evaluated. -/
theorem fixed_support (a b k : ℕ)
    (e : Coordinates (dim a b) ≃ₗ[ℂ] Coordinates (dim a b))
    (c : Chain (2*k) (HSpace (dim a b))) (hx : ChainIn (image e (variety a b)) c)
    (hz : IsCycle c) :
    ∃ u : Chain (2*k) (HSpace (dim a b)),
      ChainIn (image e (W863StandardSegre.support a b k)) u ∧ IsCycle u ∧
        ∃ v : Chain (2*k+1) (HSpace (dim a b)), ChainIn (image e (variety a b)) v ∧
          boundary (2*k) v = c-u :=
  (fixed_support_iff (image_mono e (W863StandardSegre.support_subset a b k))
    (2*k) c hx hz).mpr (all_classes a b k e _)

/-- A complete instance of the registered implication for this class of
smooth projective varieties, with its exact inclusion, dimension and chain
requirements. This does not assert the statement for an arbitrary variety. -/
theorem registered_case (a b : ℕ)
    (e : Coordinates (dim a b) ≃ₗ[ℂ] Coordinates (dim a b)) :
    let X := image e (variety a b)
    SmoothProj (dim a b) (a+b) X ∧
      ∀ k : ℕ, k ≤ a+b → ∀ c : Chain (2*k) (HSpace (dim a b)),
        ChainIn X c → IsSmoothChain c → IsCycle c →
        (∀ ω : AmbientForm (HSpace (dim a b)) (2*k), OffDiagonalTest X (a+b) k ω → period ω c = 0) →
        ∃ Y : Set (HSpace (dim a b)), Y ⊆ X ∧ SmallSupport (dim a b) k Y ∧
          ∃ u : Chain (2*k) (HSpace (dim a b)), ChainIn Y u ∧ IsCycle u ∧
            ∃ v : Chain (2*k+1) (HSpace (dim a b)), ChainIn X v ∧ boundary (2*k) v = c-u := by
  refine ⟨smoothProj_image e (W863SegreSmooth.smoothProj_product a b), ?_⟩
  intro k _ c hx _ hz _
  exact ⟨image e (W863StandardSegre.support a b k),
    image_mono e (W863StandardSegre.support_subset a b k),
    smallSupport_image e (W863StandardSegre.support_small a b k), fixed_support a b k e c hx hz⟩

end W863TransformedSegre
