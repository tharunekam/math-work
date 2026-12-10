import ScheduledForestEmbedding
import ForestOrderKey

/-! # Embedding forests of bounded finite height -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- A forest on at most aleph-one vertices whose branches have bounded
finite length embeds in the corresponding uncountable-degree layers.
No prearranged enumeration of its vertices is required. -/
theorem embed_bounded_forest_in_degree_layers {X V : Type} (small : #X ≤ ℵ₁)
    (G : SimpleGraph V) (parent : X → Option X) (remaining : X → ℕ) (bound : ℕ)
    (bounded : ∀ x, remaining x ≤ bound) (height : ∀ x p, parent x = some p → remaining p = remaining x+1)
    (roots : ∀ x, parent x = none → ¬ (uncountableDegreeLayers G (remaining x)).Countable)
    (D : Set V) (forbid : D.Countable) :
    ∃ f : X → V, Function.Injective f ∧
      (∀ x, f x ∈ uncountableDegreeLayers G (remaining x) ∧ f x ∉ D) ∧
      ∀ x p, parent x = some p → G.Adj (f p) (f x) := by
  classical
  let K := (ω_ 1 : Ordinal.{0}).ToType
  obtain ⟨code⟩ := (Cardinal.le_def X K).mp (by simpa [K] using small)
  let level (x : X) := bound - remaining x
  have lower (x p : X) (h : parent x = some p) : level p < level x := by
    have hp := height x p h
    have le := bounded p
    dsimp only [level]
    omega
  obtain ⟨key,inj,precedes,short⟩ := forest_order_key OMA.Erdos601EHM.countable_Iic_omega1 code parent level lower
  let _ : LinearOrder X := LinearOrder.lift' key inj
  let _ : WellFoundedLT X := ⟨InvImage.wf key wellFounded_lt⟩
  exact embed_scheduled_forest_in_degree_layers short G parent remaining precedes height roots D forbid

/-- Each rayless graph missing a full independent copy on an
uncountable principal limit contains every forest of bounded finite
height on at most aleph-one vertices even after any countable deletion. -/
theorem negative_principal_contains_bounded_forest {X V : Type} [LinearOrder V] [WellFoundedLT V]
    (small : #X ≤ ℵ₁) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    {α : Ordinal.{0}} (lim : Order.IsSuccLimit α) (principal : Ordinal.IsPrincipal (·+·) α)
    (uncountable : ℵ₀ < α.card) (size : typeLT V = α) (absent : α ∉ independentSpectrum G)
    (parent : X → Option X) (remaining : X → ℕ) (bound : ℕ) (bounded : ∀ x, remaining x ≤ bound)
    (height : ∀ x p, parent x = some p → remaining p = remaining x+1)
    (D : Set V) (forbid : D.Countable) :
    ∃ f : X → V, Function.Injective f ∧ (∀ x, f x ∉ D) ∧
      ∀ x p, parent x = some p → G.Adj (f p) (f x) := by
  have large (n : ℕ) : ¬ (uncountableDegreeLayers G n).Countable := by
    intro thin
    let _ := thin.to_subtype
    have full := uncountableDegreeLayers_full G rayless lim principal size absent n
    have eq := congrArg Ordinal.card full
    have le : #(uncountableDegreeLayers G n) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    exact uncountable.not_ge ((by simpa only [Ordinal.card_type] using eq : #(uncountableDegreeLayers G n) = α.card) ▸ le)
  obtain ⟨f,inj,live,edges⟩ := embed_bounded_forest_in_degree_layers small G parent remaining bound bounded
    height (fun x _ => large (remaining x)) D forbid
  exact ⟨f,inj,fun x => (live x).2,edges⟩

end OrdinalRay

#print axioms OrdinalRay.embed_bounded_forest_in_degree_layers
#print axioms OrdinalRay.negative_principal_contains_bounded_forest
