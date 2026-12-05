import ForestLists

open Finset

namespace W64.PairPalette

/-- Edges in a specified family incident to a vertex. -/
def incidentAt {E V : Type*} [DecidableEq V] (S : Finset E) (tail head : E → V) (u : V) :
    Finset E := S.filter fun a => tail a = u ∨ head a = u

/-- Preserve a fixed core coloring and extend it into oriented trees. A new
edge can conflict with a core edge only at its tail. The singleton and union
budgets include the number of incident core edges. -/
theorem decorate_colored_core {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (core P : Finset E) (separate : Disjoint core P) (tail head : E → V) (level : V → ℕ)
    (growth : ∀ e ∈ P, level (tail e) < level (head e))
    (childUnique : Set.InjOn head (P : Set E))
    (clear : ∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b)
    (fallback : C) (c : E → C) (L : E → Finset C)
    (old : ∀ a ∈ core, ∀ b ∈ core, a ≠ b → endpointsMeet tail head a b → c a ≠ c b)
    (single : ∀ e ∈ P, (P.filter (fun a => head a = tail e)).card +
      (incidentAt core tail head (tail e)).card < (L e).card)
    (pair : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → tail e = tail f →
      (incidentAt P tail head (tail e)).card + (incidentAt core tail head (tail e)).card ≤
      (L e ∪ L f).card) :
    ∃ d : E → C, (∀ e, e ∉ P → d e = c e) ∧ (∀ e ∈ P, d e ∈ L e) ∧
      ∀ a ∈ core ∪ P, ∀ b ∈ core ∪ P, a ≠ b → endpointsMeet tail head a b → d a ≠ d b := by
  classical
  let used (u : V) := (incidentAt core tail head u).image c
  let avail (e : E) := L e \ used (tail e)
  have cap (u : V) : (used u).card ≤ (incidentAt core tail head u).card := card_image_le
  have one (e) (he : e ∈ P) :
      (P.filter (fun a => head a = tail e)).card < (avail e).card := by
    have sub : (L e).card ≤ (avail e).card + (used (tail e)).card := card_le_card_sdiff_add_card
    have bound := single e he
    have coreBound := cap (tail e)
    omega
  have two (e) (he : e ∈ P) (f) (hf : f ∈ P) (ne : e ≠ f) (same : tail e = tail f) :
      (incidentAt P tail head (tail e)).card ≤ (avail e ∪ avail f).card := by
    have sub : (L e ∪ L f) \ used (tail e) ⊆ avail e ∪ avail f := by
      intro k hk
      obtain ⟨listed, free⟩ := mem_sdiff.mp hk
      rcases mem_union.mp listed with ke | kf
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ke,free⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨kf,same ▸ free⟩)
    have budget := pair e he f hf ne same
    have diff : (L e ∪ L f).card ≤ ((L e ∪ L f) \ used (tail e)).card +
      (used (tail e)).card := card_le_card_sdiff_add_card
    have leftBound := card_le_card sub
    have coreBound := cap (tail e)
    omega
  obtain ⟨g, listed, forestProper⟩ :=
    forest_root_lists_coloring P tail head level growth childUnique fallback avail one two
  have boundary (a) (ha : a ∈ P) (b) (hb : b ∈ core) (rel : endpointsMeet tail head a b) :
      g a ≠ c b := by
    intro eqn
    have touches : tail b = tail a ∨ head b = tail a := by
      rcases rel with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact ((clear a ha b hb).1 h).elim
      · exact ((clear a ha b hb).2 h).elim
    exact (mem_sdiff.mp (listed a ha)).2
      (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,touches⟩, eqn.symm⟩)
  let d (a : E) := if a ∈ P then g a else c a
  have outside (a) (ha : a ∉ P) : d a = c a := by simp [d, ha]
  have onCore (a) (ha : a ∈ core) : d a = c a :=
    outside a (fun ap => disjoint_left.mp separate ha ap)
  have onP (a) (ha : a ∈ P) : d a = g a := by simp [d, ha]
  refine ⟨d, outside, ?_, ?_⟩
  · intro a ha
    rw [onP a ha]
    exact (mem_sdiff.mp (listed a ha)).1
  · intro a ha b hb ne rel
    rcases mem_union.mp ha with ac | ap <;> rcases mem_union.mp hb with bc | bp
    · rw [onCore a ac, onCore b bc]
      exact old a ac b bc ne rel
    · rw [onCore a ac, onP b bp]
      refine (boundary b bp a ac ?_).symm
      rcases rel with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    · rw [onP a ap, onCore b bc]
      exact boundary a ap b bc rel
    · rw [onP a ap, onP b bp]
      exact forestProper a ap b bp ne rel

/-- The incidence list inequality supplies the singleton budget for any
decoration of a subcubic core. At a forest child, no core color is present.
At a root, at most three core colors must be excluded. -/
theorem decorate_subcubic_core {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]
    (core P : Finset E) (separate : Disjoint core P) (tail head : E → V) (level : V → ℕ)
    (growth : ∀ e ∈ P, level (tail e) < level (head e))
    (childUnique : Set.InjOn head (P : Set E))
    (clear : ∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b)
    (fallback : C) (c : E → C) (L : E → Finset C)
    (old : ∀ a ∈ core, ∀ b ∈ core, a ≠ b → endpointsMeet tail head a b → c a ≠ c b)
    (degree : V → ℕ)
    (subcubic : ∀ u, (incidentAt core tail head u).card ≤ 3)
    (budget : ∀ u, (incidentAt P tail head u).card + (incidentAt core tail head u).card ≤ degree u)
    (size : ∀ e ∈ P, degree (tail e) + degree (head e) + 2 ≤ 2 * (L e).card)
    (pair : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → tail e = tail f → degree (tail e) ≤ (L e ∪ L f).card) :
    ∃ d : E → C, (∀ e, e ∉ P → d e = c e) ∧ (∀ e ∈ P, d e ∈ L e) ∧
      ∀ a ∈ core ∪ P, ∀ b ∈ core ∪ P, a ≠ b → endpointsMeet tail head a b → d a ≠ d b := by
  classical
  apply decorate_colored_core core P separate tail head level growth childUnique clear fallback c L old
  · intro e he
    let I := P.filter (fun a => head a = tail e)
    change I.card + (incidentAt core tail head (tail e)).card < (L e).card
    have tailPos : 0 < (incidentAt P tail head (tail e)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
    have headPos : 0 < (incidentAt P tail head (head e)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, Or.inr rfl⟩⟩
    have tailBound := budget (tail e)
    have headBound := budget (head e)
    have listBound := size e he
    by_cases incoming : I.Nonempty
    · obtain ⟨a, ha⟩ := incoming
      have ae := (mem_filter.mp ha).2
      have atMostOne : I.card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact childUnique (mem_filter.mp ha).1 (mem_filter.mp hb).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have noCore : incidentAt core tail head (tail e) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨bc, meets⟩ := mem_filter.mp hb
        rcases meets with h | h
        · exact (clear a (mem_filter.mp ha).1 b bc).1 (ae.trans h.symm)
        · exact (clear a (mem_filter.mp ha).1 b bc).2 (ae.trans h.symm)
      rw [noCore, card_empty]
      omega
    · have empty : I.card = 0 := by simp [not_nonempty_iff_eq_empty.mp incoming]
      have coreBound := subcubic (tail e)
      omega
  · intro e he f hf ne same
    exact (budget (tail e)).trans (pair e he f hf ne same)

end W64.PairPalette
