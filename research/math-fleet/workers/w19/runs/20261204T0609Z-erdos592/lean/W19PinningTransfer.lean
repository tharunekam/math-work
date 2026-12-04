import W19OrdinalCoreNarrow

/-!
Pinning maps preserve the full order type of images of full-type subsets.
They need not be injective or order preserving. Pulling back a finite-clique
countergraph along such a map transfers a negative partition relation.

This module proves the transfer, not the existence of Galvin--Larson pinning
maps for decomposable countable ordinal exponents.
-/

namespace W19PinningTransfer

open Ordinal W19OrdinalCoreNarrow

universe u

/-- The exact full-order-type image property, on arbitrary well-orders. -/
def IsPinning {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] (f : V → W) : Prop :=
  ∀ S : Set V, typeLT S = typeLT V → typeLT (f '' S) = typeLT W

/-- Pinning on the canonical carriers of two ordinals. -/
def Pins (α β : Ordinal.{u}) : Prop :=
  ∃ f : α.ToType → β.ToType, IsPinning f

theorem isPinning_id (V : Type u) [LinearOrder V] [WellFoundedLT V] :
    IsPinning (id : V → V) := by
  intro S hS
  change typeLT (id '' S) = typeLT V
  rw [Set.image_id]
  exact hS

theorem IsPinning.comp {U V W : Type u}
    [LinearOrder U] [WellFoundedLT U]
    [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W]
    {f : U → V} {g : V → W} (hg : IsPinning g) (hf : IsPinning f) :
    IsPinning (g ∘ f) := by
  intro S hS
  change typeLT ((g ∘ f) '' S) = typeLT W
  have hset : (g ∘ f) '' S = g '' (f '' S) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hset]
  exact hg (f '' S) (hf S hS)

theorem pins_iff (α β : Ordinal.{u}) :
    Pins α β ↔ ∃ f : α.ToType → β.ToType,
      ∀ S : Set α.ToType, typeLT S = α → typeLT (f '' S) = β := by
  simp only [Pins, IsPinning, type_toType]

theorem Pins.refl (α : Ordinal.{u}) : Pins α α :=
  ⟨id, isPinning_id _⟩

theorem Pins.trans {α β γ : Ordinal.{u}}
    (hab : Pins α β) (hbc : Pins β γ) : Pins α γ := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨g, hg⟩ := hbc
  exact ⟨g ∘ f, hg.comp hf⟩

/-- A homomorphism cannot collapse distinct vertices of a clique. In
particular arbitrary, possibly noninjective graph pullback preserves clique
freeness. -/
theorem cliqueFree_comap {V W : Type u} (f : V → W) (G : SimpleGraph W)
    {n : ℕ} (hG : G.CliqueFree n) : (G.comap f).CliqueFree n := by
  classical
  intro S hS
  apply hG (S.image f)
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hS.isClique hx hy (fun hxy => hne (congrArg f hxy))
  · refine (Finset.card_image_iff.mpr ?_).trans hS.card_eq
    intro x hx y hy heq
    by_contra hne
    have hadj : G.Adj (f x) (f y) := hS.isClique hx hy hne
    exact hadj.ne heq

/-- Independence passes to images for the same arbitrary pullback map. -/
theorem independent_image_comap {V W : Type u} (f : V → W)
    (G : SimpleGraph W) {S : Set V} (hS : (G.comap f).IsIndepSet S) :
    G.IsIndepSet (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact hS hx hy (fun hxy => hne (congrArg f hxy))

/-- A positive diagonal partition relation descends along a pinning map. -/
theorem Pins.ramsey {α β : Ordinal.{u}} (hpin : Pins α β) (n : ℕ)
    (hα : OrdinalCardinalRamsey α α n) : OrdinalCardinalRamsey β β n := by
  obtain ⟨f, hf⟩ := (pins_iff α β).mp hpin
  apply (ordinalCardinalRamsey_nat_iff β β n).mpr
  intro G hG
  obtain ⟨S, hS, htype⟩ :=
    (ordinalCardinalRamsey_nat_iff α α n).mp hα (G.comap f)
      (cliqueFree_comap f G hG)
  exact ⟨f '' S, independent_image_comap f G hS, hf S htype⟩

/-- The exact countergraph-transfer implication. No injectivity or
monotonicity assumption on the pinning map is used. -/
theorem Pins.negative {α β : Ordinal.{u}} (hpin : Pins α β) (n : ℕ)
    (hβ : ¬ OrdinalCardinalRamsey β β n) :
    ¬ OrdinalCardinalRamsey α α n :=
  fun hα => hβ (hpin.ramsey n hα)

end W19PinningTransfer
