import Mathlib

namespace PinnedPencils

noncomputable section
open Finset
open scoped Classical

/-- The largest K values of a finite linearly ordered set. -/
def top {β : Type*} [LinearOrder β] (K : ℕ) (L : Finset β) : Finset β :=
  L.filter fun x => (L.filter (x < ·)).card < K

@[simp] theorem mem_top {β : Type*} [LinearOrder β] {K : ℕ} {L : Finset β} {x : β} :
    x ∈ top K L ↔ x ∈ L ∧ (L.filter (x < ·)).card < K := Finset.mem_filter

private theorem top_insert_min {β : Type*} [LinearOrder β] (K : ℕ) {s : Finset β}
    {a : β} (lower : ∀ b ∈ s, a < b) :
    top K (insert a s) = if s.card < K then insert a (top K s) else top K s := by
  classical
  have fresh : a ∉ s := fun h => (lt_irrefl a) (lower a h)
  have at_min : (insert a s).filter (a < ·) = s := by
    ext y
    rw [mem_filter, mem_insert]
    constructor
    · rintro ⟨eq | hy, hlt⟩
      · subst y
        exact (lt_irrefl _ hlt).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy,lower y hy⟩
  have old_rank {y : β} (hy : y ∈ s) :
      (insert a s).filter (y < ·) = s.filter (y < ·) := by
    simp [Finset.filter_insert, not_lt_of_ge (lower y hy).le]
  ext y
  by_cases eq : y = a
  · subst y
    by_cases h : s.card < K <;> simp [h, at_min, fresh]
  · by_cases hy : y ∈ s
    · by_cases h : s.card < K <;> simp [eq, hy, h, old_rank hy]
    · by_cases h : s.card < K <;> simp [eq, hy, h]

theorem card_top {β : Type*} [LinearOrder β] (K : ℕ) (L : Finset β) :
    (top K L).card = min K L.card := by
  classical
  induction L using Finset.induction_on_min with
  | empty => simp [top]
  | insert a s lower ih =>
    have fresh : a ∉ s := fun h => (lt_irrefl a) (lower a h)
    have outside : a ∉ top K s := fun h => fresh (mem_top.mp h).1
    rw [top_insert_min K lower, Finset.card_insert_of_notMem fresh]
    by_cases h : s.card < K
    · rw [if_pos h, Finset.card_insert_of_notMem outside, ih]
      omega
    · rw [if_neg h, ih]
      omega

/-- Points with fewer than K larger keys in their row. -/
def high {α β : Type*} [LinearOrder β] (K : ℕ) (S : Finset α) (f : α → β) : Finset α :=
  S.filter fun u => (S.filter fun v => f u < f v).card < K

/-- The extreme K positions at either end of the key order. -/
def ends {α β : Type*} [LinearOrder β] (K : ℕ) (S : Finset α) (f : α → β) : Finset α :=
  high K S f ∪ high (β := βᵒᵈ) K S (fun x => OrderDual.toDual (f x))

private theorem card_high_le {α β : Type*} [LinearOrder β] (K : ℕ) (S : Finset α) (f : α → β)
    (inj : Set.InjOn f (↑S : Set α)) : (high K S f).card ≤ K := by
  classical
  have map : Set.MapsTo f (↑(high K S f) : Set α) (↑(top K (S.image f)) : Set β) := by
    intro u hu
    obtain ⟨hu,small⟩ := Finset.mem_filter.mp hu
    refine mem_top.mpr ⟨mem_image_of_mem _ hu,?_⟩
    have same : (S.image f).filter (f u < ·) = (S.filter fun v => f u < f v).image f := by
      ext z
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hz⟩
        exact ⟨x,⟨hx,hz⟩,rfl⟩
      · rintro ⟨x,⟨hx,hz⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,hz⟩
    rw [same]
    exact lt_of_le_of_lt Finset.card_image_le small
  have mono : Set.InjOn f (↑(high K S f) : Set α) :=
    fun _ ha _ hb eq => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq
  calc
    (high K S f).card ≤ (top K (S.image f)).card := card_le_card_of_injOn f map mono
    _ = min K (S.image f).card := card_top _ _
    _ ≤ K := Nat.min_le_left _ _

theorem card_ends_le {α β : Type*} [LinearOrder β] (K : ℕ) (S : Finset α) (f : α → β)
    (inj : Set.InjOn f (↑S : Set α)) : (ends K S f).card ≤ 2 * K := by
  classical
  let rev := fun x => OrderDual.toDual (f x)
  have rev_inj : Set.InjOn rev (↑S : Set α) := inj
  have plus := card_high_le K S f inj
  have minus := card_high_le (β := βᵒᵈ) K S rev rev_inj
  have hunion := Finset.card_union_le (high K S f) (high (β := βᵒᵈ) K S rev)
  change (high K S f ∪ high (β := βᵒᵈ) K S rev).card ≤ 2 * K
  omega

private theorem mem_high_of_top {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {K : ℕ} {S : Finset α} {L : Finset γ} {f : α → β} {g : α → γ} {u : α} (hu : u ∈ S) (inj : Set.InjOn f (↑S : Set α))
    (outward : ∀ x ∈ S, ∀ y ∈ S, f u ≤ f x → f x < f y → g x < g y)
    (hglobal : ∀ x ∈ S, g u < g x → g x ∈ L) (large : g u ∈ top K L) :
    u ∈ high K S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨hu,lt_of_le_of_lt ?_ (mem_top.mp large).2⟩
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    have h := outward u hu x hs le_rfl hx
    exact Finset.mem_filter.mpr ⟨hglobal x hs h,h⟩
  · intro x hx y hy eq
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht,hy⟩ := Finset.mem_filter.mp hy
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((outward x hs y ht hx.le h).ne eq).elim
    · exact inj hs ht h
    · exact ((outward y ht x hs hy.le h).ne eq.symm).elim

/-- A distance in the global top K occurs at an extreme position of any row
on which distances strictly increase away from the centre key. -/
theorem mem_ends_of_top {α β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {K : ℕ} {S : Finset α} {L : Finset γ} {f : α → β} {g : α → γ} {u : α} {c : β} (hu : u ∈ S) (inj : Set.InjOn f (↑S : Set α))
    (left : ∀ x ∈ S, ∀ y ∈ S, f y ≤ c → f x < f y → g y < g x)
    (right : ∀ x ∈ S, ∀ y ∈ S, c ≤ f x → f x < f y → g x < g y)
    (hglobal : ∀ x ∈ S, g u < g x → g x ∈ L) (large : g u ∈ top K L) :
    u ∈ ends K S f := by
  classical
  rcases le_total c (f u) with h|h
  · apply Finset.mem_union_left
    exact mem_high_of_top hu inj (fun x hx y hy ux xy => right x hx y hy (h.trans ux) xy)
      hglobal large
  · apply Finset.mem_union_right
    let rev := fun x => OrderDual.toDual (f x)
    have rev_inj : Set.InjOn rev (↑S : Set α) := inj
    apply mem_high_of_top (β := βᵒᵈ) (f := rev) hu rev_inj _ hglobal large
    intro x hx y hy ux xy
    change f x ≤ f u at ux
    change f y < f x at xy
    exact left y hy x hx (ux.trans h) xy

end
end PinnedPencils
