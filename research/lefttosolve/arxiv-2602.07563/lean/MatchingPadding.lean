import MatchingExchange
import GhostLocality

noncomputable section

open Set
open scoped BigOperators
open WastlundMatchingExchange

namespace WastlundMatchingPadding

variable {K C R D : Type*}

/-- Columns outside a partial matching, to be labeled by the dummy rows. -/
abbrev Unused (c : K ↪ C) := {x : C // x ∉ range c}

def tags [Fintype C] [Fintype K] (a b : K ↪ C) : Unused a ≃ Unused b := by
  classical
  apply Fintype.equivOfCardEq
  change Fintype.card (↥(range a)ᶜ) = Fintype.card (↥(range b)ᶜ)
  rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_range, Fintype.card_range]

/-- Add one distinct dummy row at each unoccupied column of a partial matching. -/
def pad (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) : C ↪ R ⊕ D := by
  classical
  let e : Set.range c ≃ K := (Equiv.ofInjective c c.injective).symm
  let first : Set.range c ↪ R := e.toEmbedding.trans r
  let leftRight : (Set.range c ⊕ Unused c) ↪ (R ⊕ D) :=
    first.sumMap labels.toEmbedding
  exact (Equiv.Set.sumCompl (Set.range c)).symm.toEmbedding.trans leftRight

theorem pad_used (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (j : K) :
    pad r c labels (c j) = Sum.inl (r j) := by
  classical
  have hc : c j ∈ Set.range c := ⟨j,rfl⟩
  change Sum.map _ _ ((Equiv.Set.sumCompl (Set.range c)).symm (c j)) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_mem hc]
  change Sum.inl (r ((Equiv.ofInjective c c.injective).symm ⟨c j,hc⟩)) = _
  have he : (Equiv.ofInjective c c.injective).symm ⟨c j,hc⟩ = j :=
    (Equiv.ofInjective c c.injective).symm_apply_apply j
  rw [he]

theorem pad_unused (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (x : Unused c) :
    pad r c labels x = Sum.inr (labels x) := by
  classical
  change Sum.map _ _ ((Equiv.Set.sumCompl (Set.range c)).symm x.val) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_notMem x.property]
  rfl

theorem pad_dummies (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (d : D) :
    Sum.inr d ∈ Set.range (pad r c labels) := by
  refine ⟨(labels.symm d).val, ?_⟩
  simpa using pad_unused r c labels (labels.symm d)

theorem pad_cost [Fintype C] [Fintype K] (r : K ↪ R) (c : K ↪ C)
    (labels : Unused c ≃ D) (w : R → C → ℝ) :
    ∑ x, Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (pad r c labels x) =
      ∑ i, w (r i) (c i) := by
  classical
  have h (x : C) : Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (pad r c labels x) =
      ∑ i, if c i = x then w (r i) (c i) else 0 := by
    by_cases hx : x ∈ range c
    · obtain ⟨j,rfl⟩ := hx
      rw [pad_used]
      simp [c.injective.eq_iff]
    · rw [show pad r c labels x = Sum.inr (labels ⟨x,hx⟩) from pad_unused r c labels ⟨x,hx⟩]
      have hh (i : K) : c i ≠ x := fun e => hx ⟨i,e⟩
      simp [hh]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

abbrev Active (z : C ↪ R ⊕ D) := {c : C // ∃ r, z c = Sum.inl r}

def activeRows (z : C ↪ R ⊕ D) : Active z ↪ R :=
  ⟨fun x => x.property.choose, by
    intro x y h
    exact Subtype.ext (z.injective (x.property.choose_spec.trans
      ((congrArg Sum.inl h).trans y.property.choose_spec.symm)))⟩

theorem decodeEquiv (z : C ↪ R ⊕ D) (all : ∀ d : D, Sum.inr d ∈ range z) :
    Nonempty (Active z ⊕ D ≃ C) := by
  classical
  let f : Active z ⊕ D → C := Sum.elim Subtype.val (fun d => (all d).choose)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro p q h
    rcases p with x | d <;> rcases q with y | e
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = (all e).choose at h
      have hv := x.property.choose_spec.symm.trans ((congrArg z h).trans (all e).choose_spec)
      cases hv
    · change (all d).choose = y.val at h
      have hv := y.property.choose_spec.symm.trans ((congrArg z h.symm).trans (all d).choose_spec)
      cases hv
    · change (all d).choose = (all e).choose at h
      have hv := (all d).choose_spec.symm.trans ((congrArg z h).trans (all e).choose_spec)
      exact congrArg Sum.inr (Sum.inr.inj hv)
  · intro c
    cases h : z c with
    | inl r => exact ⟨Sum.inl ⟨c, ⟨r,h⟩⟩, rfl⟩
    | inr d => exact ⟨Sum.inr d, z.injective ((all d).choose_spec.trans h.symm)⟩

theorem activeCard [Fintype C] [Fintype D] (z : C ↪ R ⊕ D) [Fintype (Active z)]
    (all : ∀ d : D, Sum.inr d ∈ range z) :
    Fintype.card (Active z) + Fintype.card D = Fintype.card C := by
  classical
  obtain ⟨e⟩ := decodeEquiv z all
  simpa using Fintype.card_congr e

theorem activeCost [Fintype C] (z : C ↪ R ⊕ D) [Fintype (Active z)] (w : R → C → ℝ) :
    (∑ c, Sum.elim (fun r => w r c) (fun _ => (0:ℝ)) (z c)) =
      ∑ c : Active z, w (activeRows z c) c := by
  classical
  let source : C → ℝ := fun c => Sum.elim (fun r => w r c) (fun _ => (0:ℝ)) (z c)
  have ht (c : C) : source c = ∑ i : Active z, if i.val=c then w (activeRows z i) i else 0 := by
    cases h : z c with
    | inl r =>
      let j : Active z := ⟨c, ⟨r,h⟩⟩
      have hrow : activeRows z j = r := Sum.inl.inj (j.property.choose_spec.symm.trans h)
      have he (i : Active z) : i.val=c ↔ i=j := ⟨fun hi => Subtype.ext hi, fun hi => congrArg Subtype.val hi⟩
      simp_rw [he]
      simp [source, h, hrow, j]
    | inr d =>
      have he (i : Active z) : i.val ≠ c := by
        intro hi
        have hv := i.property.choose_spec.symm.trans ((congrArg z hi).trans h)
        cases hv
      simp [source, h, he]
  change (∑ c, source c) = _
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp

/-- In complete-board coordinates the switch is feasible for fixed-size partial
matchings because every padding row, used by both inputs, is retained. -/
theorem paddedExchange [Fintype C] (p q : C ↪ R ⊕ D) (w : C → R ⊕ D → ℝ)
    (hp : ∀ d : D, Sum.inr d ∈ range p) (hq : ∀ d : D, Sum.inr d ∈ range q)
    (h : ∑ c, w c (q c) < ∑ c, w c (p c)) :
    ∃ z : C ↪ R ⊕ D, (∑ c, w c (z c)) < ∑ c, w c (p c) ∧
      (∀ d : D, Sum.inr d ∈ range z) ∧
      ∀ a b, z a ∉ range p → z b ∉ range p → a=b := by
  obtain ⟨b, hc, shared, single⟩ := improvingExchange p q w h
  exact ⟨WastlundMatchingExchange.flip p q b, hc, fun d => shared ⟨hp d,hq d⟩, single⟩

theorem pad_real (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (y : R) :
    Sum.inl y ∈ range (pad r c labels) ↔ y ∈ range r := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : x ∈ range c
    · obtain ⟨j,rfl⟩ := h
      rw [pad_used] at hx
      exact ⟨j, Sum.inl.inj hx⟩
    · have hy := (pad_unused r c labels ⟨x,h⟩).symm.trans hx
      cases hy
  · rintro ⟨j,rfl⟩
    exact ⟨c j, pad_used r c labels j⟩

/-- At the original row/column-embedding interface, any strict improvement
implies an actual strict improvement introducing at most one unseen row. -/
theorem partialExchange [Fintype C] [Fintype K] (r₀ r₁ : K ↪ R) (c₀ c₁ : K ↪ C)
    (w : R → C → ℝ) (h : ∑ j, w (r₁ j) (c₁ j) < ∑ j, w (r₀ j) (c₀ j)) :
    ∃ (r : K ↪ R) (c : K ↪ C), (∑ j, w (r j) (c j)) < ∑ j, w (r₀ j) (c₀ j) ∧
      ∀ a b, r a ∉ range r₀ → r b ∉ range r₀ → a=b := by
  classical
  let D := Unused c₀
  let L₀ : Unused c₀ ≃ D := Equiv.refl _
  let L₁ : Unused c₁ ≃ D := tags c₁ c₀
  let p := pad r₀ c₀ L₀
  let q := pad r₁ c₁ L₁
  let W : C → R ⊕ D → ℝ := fun x => Sum.elim (fun y => w y x) (fun _ => 0)
  have hp : (∑ x, W x (p x)) = ∑ j, w (r₀ j) (c₀ j) := pad_cost _ _ _ _
  have hq : (∑ x, W x (q x)) = ∑ j, w (r₁ j) (c₁ j) := pad_cost _ _ _ _
  obtain ⟨z,hz,all,single⟩ := paddedExchange p q W
    (pad_dummies _ _ _) (pad_dummies _ _ _) (hq.trans_lt (h.trans_eq hp.symm))
  have hD : Fintype.card D = Fintype.card C - Fintype.card K := by
    change Fintype.card (↥(range c₀)ᶜ) = _
    rw [Fintype.card_compl_set, Fintype.card_range]
  have hcard := activeCard z all
  have hle := Fintype.card_le_of_injective _ c₀.injective
  have he : Fintype.card K = Fintype.card (Active z) := by omega
  let e := Fintype.equivOfCardEq he
  let rows : K ↪ R := e.toEmbedding.trans (activeRows z)
  let cols : K ↪ C := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hev : (∑ j, w (rows j) (cols j)) = ∑ x : Active z, w (activeRows z x) x :=
    Equiv.sum_comp e (fun x : Active z => w (activeRows z x) x)
  have hzc : (∑ x, W x (z x)) = ∑ x : Active z, w (activeRows z x) x :=
    activeCost z w
  refine ⟨rows, cols, hev.trans_lt (hzc.symm.trans_lt (hz.trans_eq hp)), ?_⟩
  intro a b ha hb
  have miss (j : K) (hm : rows j ∉ range r₀) : z (cols j) ∉ range p := by
    have hv : z (cols j) = Sum.inl (rows j) := (e j).property.choose_spec
    rw [hv]
    exact fun h' => hm ((pad_real r₀ c₀ L₀ _).mp h')
  exact cols.injective (single _ _ (miss a ha) (miss b hb))

theorem knownRowsOptimality [Fintype C] [Fintype K] [Nonempty K]
    (r₀ : K ↪ R) (c₀ : K ↪ C) (w : R → C → ℝ) (pick : C → R)
    (hout : ∀ x, pick x ∉ range r₀) (hmin : ∀ x y, y ∉ range r₀ → w (pick x) x ≤ w y x) :
    (∀ (r : K ↪ R) (c : K ↪ C), (∑ j, w (r₀ j) (c₀ j)) ≤ ∑ j, w (r j) (c j)) ↔
      ∀ (r : K ↪ R) (c : K ↪ C) (j : K), (∀ a, a ≠ j → r a ∈ range r₀) →
        (∑ i, w (r₀ i) (c₀ i)) ≤ ∑ i, WastlundGhostLocality.reduced w (range r₀) pick (r i) (c i) := by
  classical
  apply WastlundGhostLocality.optimalityCertificate hout hmin
  rintro ⟨r₁,c₁,h⟩
  obtain ⟨r,c,hl,hs⟩ := partialExchange r₀ r₁ c₀ c₁ w h
  by_cases hu : ∃ a, r a ∉ range r₀
  · obtain ⟨a,ha⟩ := hu
    refine ⟨r,c,a,?_,hl⟩
    intro j hj
    by_contra hj'
    exact hj (hs j a hj' ha)
  · exact ⟨r,c,Classical.choice inferInstance,fun a _ => by
      by_contra ha
      exact hu ⟨a,ha⟩,hl⟩

end WastlundMatchingPadding
