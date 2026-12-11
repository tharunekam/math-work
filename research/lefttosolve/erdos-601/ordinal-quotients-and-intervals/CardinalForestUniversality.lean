import CardinalScheduledForest
import CardinalForestOrderKey
import CofinalityEndpoint
import PrincipalDegreeThresholds

/-! # Universal forest embeddings at infinite cardinals -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Both the schedule and the embedding work for arbitrary infinite κ.
Level increases along edges away from roots, while remaining height drops
by one. Different components may have arbitrarily large finite height. -/
theorem embed_forest_below_cardinal {X V : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (small : #X ≤ κ) (G : SimpleGraph V) (parent : X → Option X) (level remaining : X → ℕ)
    (lower : ∀ x p, parent x = some p → level p < level x)
    (height : ∀ x p, parent x = some p → remaining p = remaining x + 1)
    (roots : ∀ x, parent x = none → κ ≤ #(cardinalDegreeLayers κ G (remaining x)))
    (D : Set V) (forbid : #D < κ) :
    ∃ f : X → V, Function.Injective f ∧
      (∀ x, f x ∈ cardinalDegreeLayers κ G (remaining x) ∧ f x ∉ D) ∧
      ∀ x p, parent x = some p → G.Adj (f p) (f x) := by
  classical
  let K := κ.ord.ToType
  obtain ⟨code⟩ := (Cardinal.le_def X K).mp (by simpa only [K,Cardinal.mk_toType,Cardinal.card_ord] using small)
  obtain ⟨key,inj,precedes,short⟩ := cardinal_forest_order_key (mk_Iic_initial_lt κ inf) code parent level lower
  let _ : LinearOrder X := LinearOrder.lift' key inj
  let _ : WellFoundedLT X := ⟨InvImage.wf key wellFounded_lt⟩
  exact embed_scheduled_forest_cardinal_layers inf short G parent remaining precedes height roots D forbid

/-- Every regular κ up to the carrier size is a forest universality
threshold in a rayless principal counterexample. In particular a regular
carrier realizes forests of its own size. -/
theorem principal_contains_forests_at_all_regular_cardinals {X V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (small : #X ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (below : κ ≤ (ω ^ η).card) (size : typeLT V = ω ^ η) (absent : ω ^ η ∉ independentSpectrum G)
    (parent : X → Option X) (level remaining : X → ℕ)
    (lower : ∀ x p, parent x = some p → level p < level x)
    (height : ∀ x p, parent x = some p → remaining p = remaining x + 1)
    (D : Set V) (forbid : #D < κ) :
    ∃ f : X → V, Function.Injective f ∧ (∀ x, f x ∉ D) ∧
      ∀ x p, parent x = some p → G.Adj (f p) (f x) := by
  have large (n : ℕ) : κ ≤ #(cardinalDegreeLayers κ G n) := by
    have eq := congrArg Ordinal.card (principal_degree_layers_at_every_regular_threshold G rayless η size absent reg below n)
    simp only [Ordinal.card_type] at eq
    exact below.trans_eq eq.symm
  obtain ⟨f,inj,inside,edges⟩ := embed_forest_below_cardinal reg.aleph0_le small G parent level remaining
    lower height (fun x _ => large (remaining x)) D forbid
  exact ⟨f,inj,fun x => (inside x).2,edges⟩

end OrdinalRay

#print axioms OrdinalRay.embed_forest_below_cardinal
#print axioms OrdinalRay.principal_contains_forests_at_all_regular_cardinals
