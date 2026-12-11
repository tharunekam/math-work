import Mathlib

namespace W57.AntitoneQuotient

theorem extreme_swap {α : Type*} [LinearOrder α] (f : α → α)
    (hf : Antitone f) (hs : Function.Surjective f) (lo hi : α)
    (hlo : ∀ x, lo ≤ x) (hhi : ∀ x, x ≤ hi) :
    f lo = hi ∧ f hi = lo := by
  obtain ⟨a, ha⟩ := hs hi
  obtain ⟨b, hb⟩ := hs lo
  constructor
  · apply le_antisymm (hhi _)
    calc
      hi = f a := ha.symm
      _ ≤ f lo := hf (hlo a)
  · apply le_antisymm _ (hlo _)
    calc
      f hi ≤ f b := hf (hhi b)
      _ = lo := hb

def walk {α : Type*} (f : α → α) (x : α) : ℕ → α
  | 0 => x
  | n+1 => f (walk f x n)

theorem walk_only_two {α : Type*} (f : α → α) (lo hi : α)
    (h₁ : f lo = hi) (h₂ : f hi = lo) (n : ℕ) :
    walk f lo n = lo ∨ walk f lo n = hi := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with h | h
    · right
      change f (walk f lo n) = hi
      rw [h, h₁]
    · left
      change f (walk f lo n) = lo
      rw [h, h₂]

theorem transitive_orbit_at_most_two {α : Type*} [LinearOrder α] (f : α → α)
    (hf : Antitone f) (hs : Function.Surjective f) (lo hi : α)
    (hlo : ∀ x, lo ≤ x) (hhi : ∀ x, x ≤ hi)
    (hcover : ∀ x, ∃ n, walk f lo n = x) :
    ∀ x, x = lo ∨ x = hi := by
  obtain ⟨h₁, h₂⟩ := extreme_swap f hf hs lo hi hlo hhi
  intro x
  obtain ⟨n, hn⟩ := hcover x
  rw [← hn]
  exact walk_only_two f lo hi h₁ h₂ n

theorem no_monotone_two_step {α : Type*} [LinearOrder α]
    (R : α → α → Prop)
    (h : ∀ {i j k l : α}, R i j → R k l → i < k → l ≤ j)
    {a b c : α} (hab : R a b) (hbc : R b c) :
    ¬ (a < b ∧ b < c) ∧ ¬ (c < b ∧ b < a) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (not_le_of_gt h₂) (h hab hbc h₁)
  · rintro ⟨h₁, h₂⟩
    exact (not_le_of_gt h₁) (h hbc hab h₂)

theorem alternating_order_step {α : Type*} [LinearOrder α]
    (R : α → α → Prop)
    (h : ∀ {i j k l : α}, R i j → R k l → i < k → l ≤ j)
    {a b c d e : α} (hab : R a b) (hbc : R b c)
    (hcd : R c d) (hde : R d e) (hac : a < c)
    (hbd : b ≠ d) (hce : c ≠ e) :
    d < b ∧ c < e := by
  have hdb : d < b := lt_of_le_of_ne (h hab hcd hac) (Ne.symm hbd)
  exact ⟨hdb, lt_of_le_of_ne (h hde hbc hdb) hce⟩

end W57.AntitoneQuotient
