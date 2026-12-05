/- SPDX-License-Identifier: Apache-2.0 -/
import W19CofinalSparseRows

namespace W97CubicFiniteDegrees
open Ordinal Set Erdos591Proof W97CubicForwardProfiles
noncomputable section

/-- Construct the cofinal independent pieces directly from the physical
length blocks using the square-independent theorem of the Erdős 591 proof.
Only the inter-block degrees are assumed finite. -/
theorem independent_of_finite_cross_degrees (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (sparse : ∀ x : Host, ∀ j : ℕ, x.len ≠ j →
      {y : Host | y.len = j ∧ G.Adj x y}.Finite) :
    ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose d hd ind using independent_blocks G free
  let pt (n : ℕ) (x : Row n) := point (n+n) (d n x)
  let A (n : ℕ) := Set.range (pt n)
  apply W97CofinalSparseRows.independent_of_cofinal_sparse_rows G A
  · intro n
    let embed (x : Row n) : A n := ⟨pt n x,x,rfl⟩
    refine ⟨n,W19NeighborhoodPruning.monoBound embed ?_⟩
    intro x y xy
    exact point_mono _ (hd n xy)
  · intro j
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact ind j x y
  · rintro i j ne _ ⟨x,rfl⟩
    have apart : (pt i x).len ≠ j+j := by change i+i ≠ j+j; omega
    apply (sparse (pt i x) (j+j) apart).subset
    rintro _ ⟨⟨y,rfl⟩,edge⟩
    exact ⟨rfl,edge⟩

end
end W97CubicFiniteDegrees
