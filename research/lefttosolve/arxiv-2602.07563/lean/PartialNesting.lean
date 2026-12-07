import MatchingPadding
import MatchingNesting

noncomputable section
open Set
open scoped BigOperators
open WastlundMatchingPadding

namespace WastlundPartialNesting

variable {K R C D : Type*}

theorem decodePartial [Fintype K] [Fintype C] [Fintype D] (z : C ↪ R ⊕ D)
    (all : ∀ d, Sum.inr d ∈ range z) (hcard : Fintype.card K + Fintype.card D = Fintype.card C)
    (w : R → C → ℝ) :
    ∃ (r : K ↪ R) (c : K ↪ C),
      ((∑ x, Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (z x)) = ∑ i, w (r i) (c i)) ∧
      ∀ x y, z x = Sum.inl y ↔ ∃ i, c i = x ∧ r i = y := by
  classical
  have hc := activeCard z all
  let e := Fintype.equivOfCardEq (show Fintype.card K = Fintype.card (Active z) by omega)
  let r := e.toEmbedding.trans (activeRows z)
  let c := e.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : Active z ↪ C)
  refine ⟨r,c,(activeCost z w).trans (Equiv.sum_comp e (fun x : Active z => w (activeRows z x) x)).symm,?_⟩
  intro x y
  constructor
  · intro h
    let q : Active z := ⟨x,⟨y,h⟩⟩
    obtain ⟨i,hi⟩ := e.surjective q
    refine ⟨i,congrArg Subtype.val hi,?_⟩
    change activeRows z (e i) = y
    rw [hi]
    exact Sum.inl.inj (q.property.choose_spec.symm.trans h)
  · rintro ⟨i,rfl,rfl⟩
    exact (e i).property.choose_spec

/-- A private row at the forbidden column makes the smaller matching and
the enlarged matching partial embeddings with the same number of slots. -/
theorem partialNested [Fintype K] [Fintype C]
    (r₀ r₁ : K ↪ R) (c₀ c₁ : K ↪ C) (j₀ : K) (w : R → C → ℝ)
    (hn : r₀ j₀ ∉ range r₁)
    (oldOpt : ∀ (r : K ↪ R) (c : K ↪ C),
      (∃ i, c i = c₀ j₀ ∧ r i = r₀ j₀) →
      (∑ i, w (r i) (c i)) ≤ ∑ i, w (r₀ i) (c₀ i) → range r₀ ⊆ range r)
    (newOpt : ∀ (r : K ↪ R) (c : K ↪ C), r₀ j₀ ∉ range r →
      (∑ i, w (r₁ i) (c₁ i)) ≤ ∑ i, w (r i) (c i)) :
    range r₀ ⊆ insert (r₀ j₀) (range r₁) := by
  classical
  let D := Unused c₀
  let L₀ : Unused c₀ ≃ D := Equiv.refl _
  let L₁ : Unused c₁ ≃ D := tags c₁ c₀
  let p := pad r₀ c₀ L₀
  let q := pad r₁ c₁ L₁
  let W : C → R ⊕ D → ℝ := fun x => Sum.elim (fun y => w y x) (fun _ => 0)
  let M : Set (R ⊕ D) := range Sum.inr
  have hc : Fintype.card K + Fintype.card D = Fintype.card C := by
    change Fintype.card K + Fintype.card (↥(range c₀)ᶜ) = _
    rw [Fintype.card_compl_set,Fintype.card_range]
    have h := Fintype.card_le_of_injective _ c₀.injective
    omega
  have hp : (∑ x, W x (p x)) = ∑ i, w (r₀ i) (c₀ i) := pad_cost _ _ _ _
  have hq : (∑ x, W x (q x)) = ∑ i, w (r₁ i) (c₁ i) := pad_cost _ _ _ _
  have mand : M ⊆ range p ∩ range q := by
    rintro _ ⟨d,rfl⟩
    exact ⟨pad_dummies _ _ _ d,pad_dummies _ _ _ d⟩
  have npriv : Sum.inl (r₀ j₀) ∉ range q := fun h => hn ((pad_real r₁ c₁ L₁ _).mp h)
  have H := WastlundMatchingNesting.nested p q W M (c₀ j₀) (Sum.inl (r₀ j₀))
    (pad_used _ _ _ j₀) npriv mand
  have P : range p ⊆ insert (Sum.inl (r₀ j₀)) (range q) := by
    apply H
    · intro z hz he hle
      obtain ⟨r,c,hcost,edges⟩ := decodePartial z (fun d => hz ⟨d,rfl⟩) hc w
      have rs := oldOpt r c ((edges _ _).mp he) (hcost.symm.trans_le (hle.trans_eq hp))
      rintro y hy
      cases y with
      | inr d => exact hz ⟨d,rfl⟩
      | inl y =>
        obtain ⟨i,hi⟩ := rs ((pad_real r₀ c₀ L₀ y).mp hy)
        exact ⟨c i,(edges _ _).mpr ⟨i,rfl,hi⟩⟩
    · intro z hz hno
      obtain ⟨r,c,hcost,edges⟩ := decodePartial z (fun d => hz ⟨d,rfl⟩) hc w
      have no : r₀ j₀ ∉ range r := by
        rintro ⟨i,hi⟩
        exact hno ⟨c i,(edges _ _).mpr ⟨i,rfl,hi⟩⟩
      exact hq.trans_le ((newOpt r c no).trans_eq hcost.symm)
  intro y hy
  obtain h | h := P ((pad_real r₀ c₀ L₀ y).mpr hy)
  · exact Or.inl (Sum.inl.inj h)
  · exact Or.inr ((pad_real r₁ c₁ L₁ y).mp h)

end WastlundPartialNesting
