import SmallerPrincipalForests
import PackingSmallBlocks

/-! # Simultaneous forest embeddings at principal ordinals -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Simultaneously embed a family of forests in an uncountable principal
counterexample. The family may have the full carrier size, even when
that size is singular. Each individual block has strictly fewer vertices
than the carrier, and there is no common upper bound on the block sizes. -/
theorem pack_forests_on_uncountable_principal {I V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (uncountable : ℵ₀ < (ω ^ η).card) (absent : ω ^ η ∉ independentSpectrum G)
    (indices : #I ≤ (ω ^ η).card) (B : I → Type) (small : ∀ i, #(B i) < (ω ^ η).card)
    (parent : ∀ i, B i → Option (B i)) (level remaining : ∀ i, B i → ℕ)
    (lower : ∀ i x p, parent i x = some p → level i p < level i x)
    (height : ∀ i x p, parent i x = some p → remaining i p = remaining i x + 1)
    (D : Set V) (forbid : #D < (ω ^ η).card) :
    ∃ f : (Σ i, B i) → V, Function.Injective f ∧ (∀ x, f x ∉ D) ∧
      ∀ i x p, parent i x = some p → G.Adj (f ⟨i,p⟩) (f ⟨i,x⟩) := by
  let P (i : I) (g : B i → V) := ∀ x p, parent i x = some p → G.Adj (g p) (g x)
  apply pack_robust_small_blocks uncountable.le indices B small P _ D forbid
  intro i F few
  obtain ⟨f,inj,out,edges⟩ := principal_contains_forest_below_carrier G rayless η size uncountable
    absent (small i) (parent i) (level i) (remaining i) (lower i) (height i) F few
  exact ⟨f,inj,edges,out⟩

end OrdinalRay

#print axioms OrdinalRay.pack_forests_on_uncountable_principal
