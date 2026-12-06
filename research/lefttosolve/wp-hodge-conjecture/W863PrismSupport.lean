import W863OrdinaryPrismSupport
import W863SmoothSupport

/-! Smoothness and support of the simplicial prism on rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport W863SmoothSupport
open CategoryTheory

theorem smooth_inside_prism {n j : ℕ} {f g : singularSet (HSpace n) ⟶ singularSet (HSpace n)}
    (H : SSet.Homotopy f g) (X : Set (HSpace n)) (c : Chain j (HSpace n))
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X)
    (smooth : ∀ s ∈ c.support, ∀ i : Fin (j+1), IsSmoothSimplex (piece H i s)) :
    ChainIn X (prism H j c) ∧ IsSmoothChain (prism H j c) := by
  apply (mem_chains _ X _).mp
  exact prism_mem H _ c (fun s hs i =>
    ⟨Finsupp.single_mem_supported ℚ _ (inside s hs i),
      Finsupp.single_mem_supported ℚ _ (smooth s hs i)⟩)

end W863PrismSupport
