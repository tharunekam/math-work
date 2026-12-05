import DecoratedCore
import StarIncidences

open Finset

namespace W64.PairPalette

/-- Extend a fixed coloring of the heavy supports and a subcubic pair core
over rooted trees of pairs. Heavy colors are injective and both the core
and the heavy supports keep their given colors. -/
theorem color_decorated_supports {n : ℕ} (core P H : Finset (Finset (Fin n)))
    (separate : Disjoint core P) (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ)
    (shape : ∀ a ∈ core ∪ P, a = {tail a, head a})
    (pair : ∀ a ∈ core ∪ P, a.card = 2)
    (growth : ∀ a ∈ P, level (tail a) < level (head a))
    (childUnique : Set.InjOn head (P : Set (Finset (Fin n))))
    (clear : ∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b)
    (subcubic : ∀ u, (core.filter (fun a => u ∈ a)).card ≤ 3)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (old : ∀ a ∈ core ∪ H, ∀ b ∈ core ∪ H, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ d : Finset (Fin n) → Fin n, (∀ a, a ∉ P → d a = c a) ∧
      ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  let F := core ∪ P
  let degree (u : Fin n) := (F.filter (fun a => u ∈ a)).card
  let L (a : Finset (Fin n)) := pairList H c (tail a) (head a)
  have coreSub : core ⊆ F := fun _ ha => mem_union_left _ ha
  have forestSub : P ⊆ F := fun _ ha => mem_union_right _ ha
  have member (a) (ha : a ∈ F) (u : Fin n) : u ∈ a ↔ u = tail a ∨ u = head a := by
    have eq := congrArg (fun b : Finset (Fin n) => u ∈ b) (shape a ha)
    change (u ∈ a) = (u ∈ ({tail a, head a} : Finset (Fin n))) at eq
    rw [eq, mem_insert, mem_singleton]
  have meet (a) (ha : a ∈ F) (b) (hb : b ∈ F) :
      endpointsMeet tail head a b ↔ (a ∩ b).Nonempty := by
    constructor
    · intro rel
      rcases rel with h | h | h | h
      · exact ⟨tail a, mem_inter.mpr ⟨(member a ha _).2 (Or.inl rfl), (member b hb _).2 (Or.inl h)⟩⟩
      · exact ⟨tail a, mem_inter.mpr ⟨(member a ha _).2 (Or.inl rfl), (member b hb _).2 (Or.inr h)⟩⟩
      · exact ⟨head a, mem_inter.mpr ⟨(member a ha _).2 (Or.inr rfl), (member b hb _).2 (Or.inl h)⟩⟩
      · exact ⟨head a, mem_inter.mpr ⟨(member a ha _).2 (Or.inr rfl), (member b hb _).2 (Or.inr h)⟩⟩
    · rintro ⟨u, hu⟩
      rcases (member a ha _).1 (mem_inter.mp hu).1 with h | h <;>
        rcases (member b hb _).1 (mem_inter.mp hu).2 with k | k
      · exact Or.inl (h.symm.trans k)
      · exact Or.inr (Or.inl (h.symm.trans k))
      · exact Or.inr (Or.inr (Or.inl (h.symm.trans k)))
      · exact Or.inr (Or.inr (Or.inr (h.symm.trans k)))
  have coreAt (u : Fin n) : incidentAt core tail head u = core.filter (fun a => u ∈ a) :=
    oriented_pair_filter core tail head (fun a ha => shape a (coreSub ha)) u
  have total (u : Fin n) :
      (incidentAt P tail head u).card + (incidentAt core tail head u).card ≤ degree u := by
    have forestAt := oriented_pair_filter P tail head (fun a ha => shape a (forestSub ha)) u
    change ((P.filter (fun a => tail a = u ∨ head a = u)).card + _) ≤ _
    rw [forestAt, coreAt]
    have dis : Disjoint (core.filter (fun a => u ∈ a)) (P.filter (fun a => u ∈ a)) :=
      disjoint_left.mpr (fun _ hc hp => disjoint_left.mp separate (mem_filter.mp hc).1 (mem_filter.mp hp).1)
    have cover : core.filter (fun a => u ∈ a) ∪ P.filter (fun a => u ∈ a) ⊆ F.filter (fun a => u ∈ a) := by
      intro a ha
      rcases mem_union.mp ha with ac | ap
      · exact mem_filter.mpr ⟨coreSub (mem_filter.mp ac).1, (mem_filter.mp ac).2⟩
      · exact mem_filter.mpr ⟨forestSub (mem_filter.mp ap).1, (mem_filter.mp ap).2⟩
    have bound := card_le_card cover
    rw [card_union_of_disjoint dis] at bound
    simpa only [degree, Nat.add_comm] using bound
  have incidence (u : Fin n) := heavy_pair_incidence F H pair large linear u
  have palette (u : Fin n) : 2 * (heavyColors H c u).card + degree u + 1 ≤ n := by
    have upper : (heavyColors H c u).card ≤ (H.filter fun A => u ∈ A).card := card_image_le
    have bound := incidence u
    change 2 * _ + (F.filter (fun a => u ∈ a)).card + 1 ≤ n
    omega
  have listSize (a : Finset (Fin n)) : degree (tail a) + degree (head a) + 2 ≤ 2 * (L a).card :=
    residual_list (heavyColors H c (tail a)) (heavyColors H c (head a)) (palette _) (palette _)
  have linH (a) (ha : a ∈ H) (b) (hb : b ∈ H) (ne : a ≠ b) :=
    linear a (mem_union_right _ ha) b (mem_union_right _ hb) ne
  have pairUnion (a) (ha : a ∈ P) (b) (hb : b ∈ P) (ne : a ≠ b) (same : tail a = tail b) :
      degree (tail a) ≤ (L a ∪ L b).card := by
    have different : head a ≠ head b := fun h => ne (childUnique ha hb h)
    have bound := le_card_union_pairList H c linH inj different (incidence (tail a))
    simpa only [L, degree, ← same] using bound
  obtain ⟨d, keep, listed, proper⟩ := decorate_subcubic_core core P separate tail head level
    growth childUnique clear (c ∅) c L
    (fun a ha b hb ne rel => old a (mem_union_left _ ha) b (mem_union_left _ hb) ne
      ((meet a (coreSub ha) b (coreSub hb)).1 rel))
    degree (fun u => by rw [coreAt]; exact subcubic u) total (fun a _ => listSize a) pairUnion
  have keepH (A) (hA : A ∈ H) : d A = c A := by
    apply keep
    intro ap
    have big := large A hA
    have small := pair A (forestSub ap)
    omega
  have keepC (a) (ha : a ∈ core) : d a = c a :=
    keep a (fun ap => disjoint_left.mp separate ha ap)
  have cross (a) (ha : a ∈ F) (b) (hb : b ∈ H) (ne : a ≠ b) (hit : (a ∩ b).Nonempty) :
      d a ≠ d b := by
    rcases mem_union.mp ha with ac | ap
    · rw [keepC a ac, keepH b hb]
      exact old a (mem_union_left _ ac) b (mem_union_right _ hb) ne hit
    · obtain ⟨u, hu⟩ := hit
      have blocked : c b ∈ heavyColors H c u :=
        mem_heavyColors_iff.mpr ⟨b, hb, (mem_inter.mp hu).2, rfl⟩
      have allowed := (mem_sdiff.mp (listed a ap)).2
      rw [keepH b hb]
      intro same
      apply allowed
      rw [same]
      rcases (member a (forestSub ap) _).1 (mem_inter.mp hu).1 with h | h
      · exact mem_union_left _ (h ▸ blocked)
      · exact mem_union_right _ (h ▸ blocked)
  refine ⟨d, keep, ?_⟩
  intro a ha b hb ne hit
  rcases mem_union.mp ha with af | ah <;> rcases mem_union.mp hb with bf | bh
  · exact proper a af b bf ne ((meet a af b bf).2 hit)
  · exact cross a af b bh ne hit
  · have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
    exact (cross b bf a ah ne.symm rev).symm
  · rw [keepH a ah, keepH b bh]
    exact fun h => ne (inj ah bh h)

end W64.PairPalette
