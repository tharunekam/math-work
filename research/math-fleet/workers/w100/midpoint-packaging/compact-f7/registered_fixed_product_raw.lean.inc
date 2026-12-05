noncomputable section
open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
namespace MidpointCatalogBridge.FixedProduct

theorem registered_fixed_product_of_raw_scalar_law (raw : MidpointCatalogJets.RawScalarJetAmplitudeLaw)
    {d : ℕ} {Ω : Set (Space d)} {B : Space d → ConnectionTensor d} (hΩ : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ B Ω) (sym : ∀ y ∈ Ω, CubicSymmetric (B y))
    (midpoint : MidpointInvariant Ω B) (p : Space d) (s : ℝ) (sub : ball p s ⊆ Ω)
    (z : Space d) (fixedZ : ∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) (y : Space d) (hy : y ∈ ball p s) (v : Space d) :
    ∀ q ∈ ball p s, fderiv ℝ B q (B y z v) = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) (B y z v) w = 0 :=
  registered_fixed_product (MidpointCatalogJets.native_scalar_law_of_raw raw) hΩ smooth sym midpoint
    p s sub z fixedZ y hy v

#print axioms registered_fixed_product_of_raw_scalar_law
end MidpointCatalogBridge.FixedProduct
end
