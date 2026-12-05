import FormalConjectures.Other.Rule30

/-! # Two western stripe histories for isolated black clocks

The two infinite histories have opposite exterior cells for every even-supported clock.
-/

namespace W51.StripeWitnesses

def evenBit (n : ℕ) : Bool := decide (n % 2 = 0)

private theorem even_succ (n : ℕ) : evenBit (n + 1) = !(evenBit n) := by
  by_cases h : n % 2 = 0
  · have hn : (n + 1) % 2 = 1 := by omega
    simp [evenBit, h, hn]
  · have hn : (n + 1) % 2 = 0 := by omega
    simp [evenBit, h, hn]

private theorem stripe_tick (j : ℕ) :
    evenBit (j + 1) = xor (evenBit (j + 2)) (evenBit (j + 1) || evenBit j) := by
  rw [show j + 2 = (j + 1) + 1 by omega, even_succ (j + 1), even_succ j]
  cases evenBit j <;> rfl

/-- R2's two evolution equations and its required law at black ticks, with no finiteness clause. -/
def Admissible (w : ℕ → Bool) (X : ℕ → ℕ → Bool) : Prop :=
  (∀ t, X (t + 1) 0 = xor (X t 1) (X t 0 || w t)) ∧
  (∀ t j, X (t + 1) (j + 1) = xor (X t (j + 2)) (X t (j + 1) || X t j)) ∧
  ∀ t, w t = true → X t 0 ≠ w (t + 1)

def stationary (_t j : ℕ) : Bool := evenBit j

def blinking (t : ℕ) : ℕ → Bool
  | 0 => evenBit t
  | j + 1 => evenBit j

theorem stationary_iff (w : ℕ → Bool) : Admissible w stationary ↔
    ∀ t, w t = true → w (t + 1) = false := by
  constructor
  · intro h t hw
    have hnext := h.2.2 t hw
    change true ≠ w (t + 1) at hnext
    cases hn : w (t + 1) with
    | false => rfl
    | true => exact False.elim (hnext hn.symm)
  · intro h
    refine ⟨?_, fun _ j => stripe_tick j, ?_⟩
    · intro t
      change true = xor false (true || w t)
      cases w t <;> rfl
    · intro t hw
      rw [h t hw]
      change true ≠ false
      decide

private theorem falls {w : ℕ → Bool} (h : ∀ t, w t = true → evenBit t = true)
    (t : ℕ) (ht : w t = true) : w (t + 1) = false := by
  cases hn : w (t + 1) with
  | false => rfl
  | true =>
    have bad := h (t + 1) hn
    rw [even_succ, h t ht] at bad
    contradiction

/-- The opposite stripe, with one blinking neighbouring cell, realizes exactly even-supported drives. -/
theorem blinking_iff (w : ℕ → Bool) : Admissible w blinking ↔
    ∀ t, w t = true → evenBit t = true := by
  constructor
  · intro h t hw
    have e := h.1 t
    change evenBit (t + 1) = xor true (evenBit t || w t) at e
    rw [hw, even_succ] at e
    cases he : evenBit t with
    | true => rfl
    | false => simp_all
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t
      change evenBit (t + 1) = xor true (evenBit t || w t)
      rw [even_succ]
      cases hw : w t with
      | false => cases evenBit t <;> rfl
      | true => rw [h t hw]; rfl
    · intro t j
      cases j with
      | zero =>
        change true = xor false (true || evenBit t)
        cases evenBit t <;> rfl
      | succ j => exact stripe_tick j
    · intro t hw
      change evenBit t ≠ w (t + 1)
      rw [h t hw, falls h t hw]
      decide

/-- At every time and positive western index, one of the two lawful histories is white. -/
theorem no_common_black (w : ℕ → Bool) (h : ∀ t, w t = true → evenBit t = true)
    (t j : ℕ) : ∃ X, Admissible w X ∧ X t (j + 1) = false := by
  cases hj : evenBit j with
  | false => exact ⟨blinking, (blinking_iff w).mpr h, hj⟩
  | true =>
    refine ⟨stationary, (stationary_iff w).mpr (falls h), ?_⟩
    change evenBit (j + 1) = false
    simp [even_succ, hj]

end W51.StripeWitnesses
