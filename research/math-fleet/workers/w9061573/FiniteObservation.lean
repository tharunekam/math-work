import Mathlib

/-! Exact finite observation and first-exclusion lemmas for the delayed singleton sieve. -/

namespace Erdos25Research

def Survives (q a : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ i, x < q i ∨ x % q i ≠ a i

def Hit (q a : ℕ → ℕ) (i x : ℕ) : Prop :=
  q i ≤ x ∧ x % q i = a i

def FirstHit (q a : ℕ → ℕ) (i x : ℕ) : Prop :=
  Hit q a i x ∧ ∀ j < i, ¬Hit q a j x

theorem index_lt_modulus {q : ℕ → ℕ} (pos : 0 < q 0) (inc : StrictMono q) (i : ℕ) :
    i < q i := by
  induction i with
  | zero => exact pos
  | succ i ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (inc (Nat.lt_succ_self i))

/-- Even when x=0, it suffices to inspect the first x indices. -/
theorem survives_iff_finite {q a : ℕ → ℕ} (pos : 0 < q 0) (inc : StrictMono q) (x : ℕ) :
    Survives q a x ↔ ∀ i < x, x < q i ∨ x % q i ≠ a i := by
  constructor
  · exact fun h i _ => h i
  · intro h i
    by_cases hi : i < x
    · exact h i hi
    · exact Or.inl (lt_of_le_of_lt (Nat.le_of_not_gt hi) (index_lt_modulus pos inc i))

theorem firstHit_unique {q a : ℕ → ℕ} {i j x : ℕ}
    (hi : FirstHit q a i x) (hj : FirstHit q a j x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hj.2 i h hi.1)
  · exact h
  · exact False.elim (hi.2 j h hj.1)

/-- The first-hit classes partition the complement of the survivor set. -/
theorem not_survives_iff_firstHit {q a : ℕ → ℕ} (x : ℕ) :
    ¬Survives q a x ↔ ∃! i, FirstHit q a i x := by
  classical
  constructor
  · intro hn
    have ex : ∃ i, Hit q a i x := by
      by_contra! none
      apply hn
      intro i
      by_cases hx : x < q i
      · exact Or.inl hx
      · exact Or.inr (fun he => none i ⟨Nat.le_of_not_gt hx, he⟩)
    have hf : FirstHit q a (Nat.find ex) x :=
      ⟨Nat.find_spec ex, fun j h => Nat.find_min ex h⟩
    exact ⟨Nat.find ex, hf, fun j hj => firstHit_unique hj hf⟩
  · rintro ⟨i, hi, _⟩ h
    rcases h i with hsmall | hdiff
    · exact (Nat.not_lt_of_ge hi.1.1) hsmall
    · exact hdiff hi.1.2

end Erdos25Research
