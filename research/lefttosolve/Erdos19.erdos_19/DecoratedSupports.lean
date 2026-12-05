import CycleDecorations
import StarIncidences

open Finset

namespace W64.PairPalette

private theorem support_palette_data {n : ℕ} (core P H : Finset (Finset (Fin n)))
    (separate : Disjoint core P) (tail head : Finset (Fin n) → Fin n)
    (shape : ∀ a ∈ core ∪ P, a = {tail a, head a}) (pair : ∀ a ∈ core ∪ P, a.card = 2)
    (childUnique : Set.InjOn head (P : Set (Finset (Fin n))))
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ degree : Fin n → ℕ,
      (∀ u, incidentAt core tail head u = core.filter (fun a => u ∈ a)) ∧
      (∀ u, (incidentAt P tail head u).card + (incidentAt core tail head u).card ≤ degree u) ∧
      (∀ a, degree (tail a) + degree (head a) + 2 ≤ 2 * (pairList H c (tail a) (head a)).card) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → tail a = tail b →
        degree (tail a) ≤ (pairList H c (tail a) (head a) ∪ pairList H c (tail b) (head b)).card := by
  classical
  let F := core ∪ P
  let degree (u : Fin n) := (F.filter (fun a => u ∈ a)).card
  let L (a : Finset (Fin n)) := pairList H c (tail a) (head a)
  have coreSub : core ⊆ F := fun _ ha => mem_union_left _ ha
  have forestSub : P ⊆ F := fun _ ha => mem_union_right _ ha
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
  exact ⟨degree, coreAt, total, listSize, pairUnion⟩

private theorem support_member {n : ℕ} {F : Finset (Finset (Fin n))}
    {tail head : Finset (Fin n) → Fin n} (shape : ∀ a ∈ F, a = {tail a, head a})
    (a) (ha : a ∈ F) (u : Fin n) : u ∈ a ↔ u = tail a ∨ u = head a := by
  have eq := congrArg (fun b : Finset (Fin n) => u ∈ b) (shape a ha)
  change (u ∈ a) = (u ∈ ({tail a, head a} : Finset (Fin n))) at eq
  rw [eq, mem_insert, mem_singleton]

private theorem support_meet {n : ℕ} {F : Finset (Finset (Fin n))}
    {tail head : Finset (Fin n) → Fin n} (shape : ∀ a ∈ F, a = {tail a, head a})
    (a) (ha : a ∈ F) (b) (hb : b ∈ F) :
    endpointsMeet tail head a b ↔ (a ∩ b).Nonempty := by
  constructor
  · intro rel
    rcases rel with h | h | h | h
    · exact ⟨tail a, mem_inter.mpr ⟨(support_member shape a ha _).2 (Or.inl rfl), (support_member shape b hb _).2 (Or.inl h)⟩⟩
    · exact ⟨tail a, mem_inter.mpr ⟨(support_member shape a ha _).2 (Or.inl rfl), (support_member shape b hb _).2 (Or.inr h)⟩⟩
    · exact ⟨head a, mem_inter.mpr ⟨(support_member shape a ha _).2 (Or.inr rfl), (support_member shape b hb _).2 (Or.inl h)⟩⟩
    · exact ⟨head a, mem_inter.mpr ⟨(support_member shape a ha _).2 (Or.inr rfl), (support_member shape b hb _).2 (Or.inr h)⟩⟩
  · rintro ⟨u, hu⟩
    rcases (support_member shape a ha _).1 (mem_inter.mp hu).1 with h | h <;>
      rcases (support_member shape b hb _).1 (mem_inter.mp hu).2 with k | k
    · exact Or.inl (h.symm.trans k)
    · exact Or.inr (Or.inl (h.symm.trans k))
    · exact Or.inr (Or.inr (Or.inl (h.symm.trans k)))
    · exact Or.inr (Or.inr (Or.inr (h.symm.trans k)))

private theorem avoids_heavy {n : ℕ} {F H : Finset (Finset (Fin n))}
    {tail head : Finset (Fin n) → Fin n} (shape : ∀ a ∈ F, a = {tail a, head a})
    (c : Finset (Fin n) → Fin n) {a b : Finset (Fin n)} (ha : a ∈ F) (hb : b ∈ H)
    {k : Fin n} (allowed : k ∈ pairList H c (tail a) (head a)) (hit : (a ∩ b).Nonempty) :
    k ≠ c b := by
  obtain ⟨u, hu⟩ := hit
  have blocked : c b ∈ heavyColors H c u :=
    mem_heavyColors_iff.mpr ⟨b, hb, (mem_inter.mp hu).2, rfl⟩
  intro same
  apply (mem_sdiff.mp allowed).2
  rw [same]
  rcases (support_member shape a ha _).1 (mem_inter.mp hu).1 with h | h
  · exact mem_union_left _ (h ▸ blocked)
  · exact mem_union_right _ (h ▸ blocked)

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
  let L (a : Finset (Fin n)) := pairList H c (tail a) (head a)
  have coreSub : core ⊆ F := fun _ ha => mem_union_left _ ha
  have forestSub : P ⊆ F := fun _ ha => mem_union_right _ ha
  obtain ⟨degree, coreAt, total, listSize, pairUnion⟩ :=
    support_palette_data core P H separate tail head shape pair childUnique large linear c inj
  obtain ⟨d, keep, listed, proper⟩ := decorate_subcubic_core core P separate tail head level
    growth childUnique clear (c ∅) c L
    (fun a ha b hb ne rel => old a (mem_union_left _ ha) b (mem_union_left _ hb) ne
      ((support_meet shape a (coreSub ha) b (coreSub hb)).1 rel))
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
    · rw [keepH b hb]
      exact avoids_heavy shape c (forestSub ap) hb (listed a ap) hit
  refine ⟨d, keep, ?_⟩
  intro a ha b hb ne hit
  rcases mem_union.mp ha with af | ah <;> rcases mem_union.mp hb with bf | bh
  · exact proper a af b bf ne ((support_meet shape a af b bf).2 hit)
  · exact cross a af b bh ne hit
  · have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
    exact (cross b bf a ah ne.symm rev).symm
  · rw [keepH a ah, keepH b bh]
    exact fun h => ne (inj ah bh h)

/-- A core of maximum degree two receives its colors together with its
rooted tree decorations. Only the original heavy colors are prescribed. -/
theorem color_decorated_cycle_supports {n : ℕ} (core P H : Finset (Finset (Fin n)))
    (separate : Disjoint core P) (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ)
    (shape : ∀ a ∈ core ∪ P, a = {tail a, head a})
    (pair : ∀ a ∈ core ∪ P, a.card = 2)
    (growth : ∀ a ∈ P, level (tail a) < level (head a))
    (childUnique : Set.InjOn head (P : Set (Finset (Fin n))))
    (clear : ∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b)
    (small : ∀ u, (core.filter (fun a => u ∈ a)).card ≤ 2)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ d : Finset (Fin n) → Fin n, (∀ a ∈ H, d a = c a) ∧
      ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  let F := core ∪ P
  let L (a : Finset (Fin n)) := pairList H c (tail a) (head a)
  obtain ⟨degree, coreAt, total, listSize, pairUnion⟩ :=
    support_palette_data core P H separate tail head shape pair childUnique large linear c inj
  obtain ⟨g, listed, proper⟩ := color_cycle_decorations core P separate tail head level
    growth childUnique clear (c ∅) L degree (fun u => by rw [coreAt]; exact small u)
    total (fun a _ => listSize a) pairUnion
  let d (a : Finset (Fin n)) := if a ∈ H then c a else g a
  have keepH (a) (ha : a ∈ H) : d a = c a := if_pos ha
  have keepF (a) (ha : a ∈ F) : d a = g a := by
    apply if_neg
    intro heavy
    have thick := large a heavy
    have thin := pair a ha
    omega
  refine ⟨d, keepH, ?_⟩
  intro a ha b hb ne hit
  rcases mem_union.mp ha with af | ah <;> rcases mem_union.mp hb with bf | bh
  · rw [keepF a af, keepF b bf]
    exact proper a af b bf ne ((support_meet shape a af b bf).2 hit)
  · rw [keepF a af, keepH b bh]
    exact avoids_heavy shape c af bh (listed a af) hit
  · rw [keepH a ah, keepF b bf]
    have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
    exact (avoids_heavy shape c bf ah (listed b bf) rev).symm
  · rw [keepH a ah, keepH b bh]
    exact fun eqn => ne (inj ah bh eqn)

end W64.PairPalette
