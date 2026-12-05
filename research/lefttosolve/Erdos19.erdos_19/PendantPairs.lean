import Mathlib

open Finset

namespace W64.PairPalette

/-- Pendant edges with a specified hub. -/
def pendantFiber {E H : Type*} [DecidableEq H] (P : Finset E) (hub : E → H) (h : H) :
    Finset E := P.filter fun e => hub e = h

/-- Hall's condition at each hub after deleting the colors occupied by the core. -/
def PendantHall {E H C : Type*} [DecidableEq H] [DecidableEq C]
    (P : Finset E) (hub : E → H) (L : E → Finset C) (reserved : H → Finset C) : Prop :=
  ∀ h (T : Finset (pendantFiber P hub h)),
    T.card ≤ (T.biUnion (fun e => L e.val \ reserved h)).card

/-- A singleton needs one unreserved color. For any larger selection, a
single pair whose union covers the hub's full degree gives Hall's bound. -/
theorem pendant_hall_of_pair_unions {E H C : Type*} [DecidableEq H] [DecidableEq C]
    (P : Finset E) (hub : E → H) (L : E → Finset C) (reserved : H → Finset C)
    (degree : H → ℕ)
    (occupied : ∀ h, (pendantFiber P hub h).card + (reserved h).card ≤ degree h)
    (single : ∀ a ∈ P, (reserved (hub a)).card < (L a).card)
    (pairs : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → hub a = hub b →
      degree (hub a) ≤ (L a ∪ L b).card) :
    PendantHall P hub L reserved := by
  classical
  intro h T
  have tc : T.card ≤ (pendantFiber P hub h).card := by
    simpa only [Fintype.card_coe] using card_le_univ T
  by_cases two : 1 < T.card
  · obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp two
    obtain ⟨ap, ah⟩ := mem_filter.mp a.property
    obtain ⟨bp, bh⟩ := mem_filter.mp b.property
    have cap := pairs a.val ap b.val bp (fun eqn => ne (Subtype.ext eqn)) (ah.trans bh.symm)
    rw [ah] at cap
    have diff : (L a.val ∪ L b.val).card ≤
        ((L a.val ∪ L b.val) \ reserved h).card + (reserved h).card := card_le_card_sdiff_add_card
    have sub : (L a.val ∪ L b.val) \ reserved h ⊆ T.biUnion (fun e => L e.val \ reserved h) := by
      intro k hk
      obtain ⟨either, free⟩ := mem_sdiff.mp hk
      rcases mem_union.mp either with ka | kb
      · exact mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨ka, free⟩⟩
      · exact mem_biUnion.mpr ⟨b, hb, mem_sdiff.mpr ⟨kb, free⟩⟩
    have part := card_le_card sub
    have total := occupied h
    omega
  · by_cases present : T.Nonempty
    · obtain ⟨a, ha⟩ := present
      obtain ⟨ap, ah⟩ := mem_filter.mp a.property
      have room := single a.val ap
      rw [ah] at room
      have diff : (L a.val).card ≤ (L a.val \ reserved h).card + (reserved h).card :=
        card_le_card_sdiff_add_card
      have sub : L a.val \ reserved h ⊆ T.biUnion (fun e => L e.val \ reserved h) :=
        fun _ hk => mem_biUnion.mpr ⟨a, ha, hk⟩
      have part := card_le_card sub
      omega
    · rw [not_nonempty_iff_eq_empty.mp present]
      simp

/-- Actual distinct representatives at one specified hub. Each chosen color
belongs to its own edge list and avoids every reserved color. -/
theorem select_pendant_star {E H C : Type*} [DecidableEq H] [DecidableEq C]
    (P : Finset E) (hub : E → H) (L : E → Finset C) (reserved : H → Finset C)
    (hall : PendantHall P hub L reserved) (h : H) :
    ∃ f : pendantFiber P hub h → C, Function.Injective f ∧ ∀ e, f e ∈ L e.val \ reserved h :=
  (all_card_le_biUnion_card_iff_exists_injective (fun e : pendantFiber P hub h =>
    L e.val \ reserved h)).mp (hall h)

/-- If each leaf-edge list has room for the whole star and its reserved core
colors, every nonempty group passes Hall's test using any one of its lists. -/
theorem pendant_hall_of_sizes {E H C : Type*} [DecidableEq H] [DecidableEq C]
    (P : Finset E) (hub : E → H) (L : E → Finset C) (reserved : H → Finset C)
    (size : ∀ e ∈ P, (pendantFiber P hub (hub e)).card + (reserved (hub e)).card ≤ (L e).card) :
    PendantHall P hub L reserved := by
  classical
  intro h T
  by_cases present : T.Nonempty
  · obtain ⟨e, he⟩ := present
    obtain ⟨ep, eh⟩ := mem_filter.mp e.property
    have cap := size e.val ep
    rw [eh] at cap
    have diff : (L e.val).card ≤ (L e.val \ reserved h).card + (reserved h).card :=
      card_le_card_sdiff_add_card
    have tc : T.card ≤ (pendantFiber P hub h).card := by
      simpa only [Fintype.card_coe] using card_le_univ T
    have sub : L e.val \ reserved h ⊆ T.biUnion (fun a => L a.val \ reserved h) :=
      fun _ ha => mem_biUnion.mpr ⟨e, he, ha⟩
    have bound := card_le_card sub
    omega
  · rw [not_nonempty_iff_eq_empty.mp present]
    simp

/-- For a pendant pair, the incidence lower bound is d+3 ≤ 2|L|. At any
hub of total degree at most four this yields all the capacities above. -/
theorem pendant_hall_of_degree_four {E H C : Type*} [DecidableEq H] [DecidableEq C]
    (P : Finset E) (hub : E → H) (L : E → Finset C) (reserved : H → Finset C)
    (degree : H → ℕ) (low : ∀ h, degree h ≤ 4)
    (occupied : ∀ h, (pendantFiber P hub h).card + (reserved h).card ≤ degree h)
    (incidence : ∀ e ∈ P, degree (hub e) + 3 ≤ 2 * (L e).card) :
    PendantHall P hub L reserved := by
  apply pendant_hall_of_sizes
  intro e ep
  have hdeg := low (hub e)
  have hcap := occupied (hub e)
  have hlist := incidence e ep
  omega

/-- Extend an actual core coloring across any number of pendant stars.
Adjacent new edges have the same hub. Core colors adjacent to a new edge
are reserved at its hub. All edges outside the new set keep their colors. -/
theorem extend_pendant_coloring {E H C : Type*} [DecidableEq E] [DecidableEq H] [DecidableEq C]
    (core P : Finset E) (separate : Disjoint core P) (hub : E → H)
    (R : E → E → Prop) (symm : ∀ ⦃a b⦄, R a b → R b a)
    (c : E → C) (L : E → Finset C) (reserved : H → Finset C)
    (old : ∀ a ∈ core, ∀ b ∈ core, a ≠ b → R a b → c a ≠ c b)
    (within : ∀ a ∈ P, ∀ b ∈ P, R a b → hub a = hub b)
    (across : ∀ a ∈ P, ∀ b ∈ core, R a b → c b ∈ reserved (hub a))
    (hall : PendantHall P hub L reserved) :
    ∃ d : E → C, (∀ a, a ∉ P → d a = c a) ∧ (∀ a ∈ P, d a ∈ L a) ∧
      ∀ a ∈ core ∪ P, ∀ b ∈ core ∪ P, a ≠ b → R a b → d a ≠ d b := by
  classical
  have chooseStar (h : H) : ∃ f : pendantFiber P hub h → C, Function.Injective f ∧
      ∀ e, f e ∈ L e.val \ reserved h :=
    select_pendant_star P hub L reserved hall h
  choose select unique listed using chooseStar
  let fresh (a : E) (ha : a ∈ P) := select (hub a) ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have lift (a) (ha : a ∈ P) (h : H) (eqn : hub a = h) :
      fresh a ha = select h ⟨a, mem_filter.mpr ⟨ha, eqn⟩⟩ := by
    subst h
    rfl
  have valid (a) (ha : a ∈ P) : fresh a ha ∈ L a \ reserved (hub a) :=
    listed (hub a) ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have distinct (a) (ha : a ∈ P) (b) (hb : b ∈ P) (ne : a ≠ b) (ab : R a b) :
      fresh a ha ≠ fresh b hb := by
    intro same
    rw [lift a ha (hub b) (within a ha b hb ab), lift b hb (hub b) rfl] at same
    exact ne (congrArg Subtype.val (unique (hub b) same))
  have avoids (a) (ha : a ∈ P) (b) (hb : b ∈ core) (ab : R a b) :
      fresh a ha ≠ c b := by
    intro eqn
    exact (mem_sdiff.mp (valid a ha)).2 (eqn.symm ▸ across a ha b hb ab)
  let d (a : E) := if ha : a ∈ P then fresh a ha else c a
  have untouched (a) (ha : a ∉ P) : d a = c a := by simp [d, ha]
  have onP (a) (ha : a ∈ P) : d a = fresh a ha := by simp [d, ha]
  have onCore (a) (ha : a ∈ core) : d a = c a :=
    untouched a (fun ap => disjoint_left.mp separate ha ap)
  refine ⟨d, untouched, ?_, ?_⟩
  · intro a ha
    rw [onP a ha]
    exact (mem_sdiff.mp (valid a ha)).1
  · intro a ha b hb ne ab
    rcases mem_union.mp ha with ac | ap <;> rcases mem_union.mp hb with bc | bp
    · rw [onCore a ac, onCore b bc]
      exact old a ac b bc ne ab
    · rw [onCore a ac, onP b bp]
      exact (avoids b bp a ac (symm ab)).symm
    · rw [onP a ap, onCore b bc]
      exact avoids a ap b bc ab
    · rw [onP a ap, onP b bp]
      exact distinct a ap b bp ne ab

end W64.PairPalette
