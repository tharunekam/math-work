import DecoratedCore
import PeelPairs

open Finset

namespace W64.PairPalette

/-- If the core has degree at most two, its own coloring is automatic.
The rest of the graph may have arbitrary degree. -/
theorem color_cycle_decorations {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (core P : Finset E) (separate : Disjoint core P) (tail head : E → V) (level : V → ℕ)
    (growth : ∀ e ∈ P, level (tail e) < level (head e))
    (childUnique : Set.InjOn head (P : Set E))
    (clear : ∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b)
    (fallback : C) (L : E → Finset C) (degree : V → ℕ)
    (small : ∀ u, (incidentAt core tail head u).card ≤ 2)
    (budget : ∀ u, (incidentAt P tail head u).card + (incidentAt core tail head u).card ≤ degree u)
    (size : ∀ e ∈ core ∪ P, degree (tail e) + degree (head e) + 2 ≤ 2 * (L e).card)
    (pair : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → tail e = tail f → degree (tail e) ≤ (L e ∪ L f).card) :
    ∃ d : E → C, (∀ e ∈ core ∪ P, d e ∈ L e) ∧
      ∀ a ∈ core ∪ P, ∀ b ∈ core ∪ P, a ≠ b → endpointsMeet tail head a b → d a ≠ d b := by
  classical
  let R (a b : E) := a ≠ b ∧ endpointsMeet tail head a b
  have symm : ∀ ⦃a b⦄, R a b → R b a := by
    intro a b ab
    refine ⟨ab.1.symm, ?_⟩
    rcases ab.2 with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  obtain ⟨c, onCore, old⟩ := color_of_peeling core L R symm (fun _ h => h.1 rfl) fallback (by
    intro S sub nonempty
    obtain ⟨e,he⟩ := nonempty
    have ec := sub he
    let X := incidentAt core tail head (tail e)
    let Y := incidentAt core tail head (head e)
    have hx : e ∈ X := mem_filter.mpr ⟨ec,Or.inl rfl⟩
    have hy : e ∈ Y := mem_filter.mpr ⟨ec,Or.inr rfl⟩
    have cover : S.filter (R e) ⊆ X.erase e ∪ Y.erase e := by
      intro f hf
      obtain ⟨fs, ne, hit⟩ := mem_filter.mp hf
      have fc := sub fs
      rcases hit with h | h | h | h
      · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨fc,Or.inl h.symm⟩⟩)
      · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨fc,Or.inr h.symm⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨fc,Or.inl h.symm⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨ne.symm, mem_filter.mpr ⟨fc,Or.inr h.symm⟩⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    rw [card_erase_of_mem hx,card_erase_of_mem hy] at bound
    have loX := card_pos.mpr ⟨e,hx⟩
    have loY := card_pos.mpr ⟨e,hy⟩
    have hiX : X.card ≤ 2 := small _
    have hiY : Y.card ≤ 2 := small _
    have dx : X.card ≤ degree (tail e) := (Nat.le_add_left _ _).trans (budget _)
    have dy : Y.card ≤ degree (head e) := (Nat.le_add_left _ _).trans (budget _)
    have sz := size e (mem_union_left _ ec)
    exact ⟨e,he,by omega⟩)
  obtain ⟨d, outside, assigned, good⟩ := decorate_subcubic_core core P separate tail head level
    growth childUnique clear fallback c L (fun a ha b hb ne h => old a ha b hb ⟨ne,h⟩) degree
    (fun u => (small u).trans (by decide)) budget (fun e he => size e (mem_union_right _ he)) pair
  refine ⟨d, ?_, good⟩
  intro e he
  rcases mem_union.mp he with hc | hp
  · rw [outside e (fun hp => disjoint_left.mp separate hc hp)]
    exact onCore e hc
  · exact assigned e hp

end W64.PairPalette
