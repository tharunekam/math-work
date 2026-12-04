import FormalConjectures.OEIS.«308734»
import Mathlib

/-! # Finite witness certificates for Sun's restricted four-square predicate

Consecutive lists of explicit exponent and root tuples certify exact intervals.
-/

namespace A308734Research

open OeisA308734

/-- Six natural numbers in the order used by the registered predicate. -/
structure Witness where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  deriving Repr

def Witness.value (w : Witness) : ℕ :=
  (2 ^ w.a * 3 ^ w.b) ^ 2 + (2 ^ w.c * 5 ^ w.d) ^ 2 + w.x ^ 2 + w.y ^ 2

/-- A supplied witness is checked using exact natural-number arithmetic. -/
def Witness.check (w : Witness) (n : ℕ) : Bool := decide (n = w.value)

/-- Consecutive entries are checked at `lo, lo+1, ...`. -/
def checkFrom (lo : ℕ) : List Witness → Bool
  | [] => true
  | w :: ws => w.check lo && checkFrom (lo + 1) ws

theorem witness_iff (n : ℕ) : A n ↔ ∃ w : Witness, w.check n = true := by
  constructor
  · rintro ⟨a, b, c, d, x, y, h⟩
    refine ⟨⟨a, b, c, d, x, y⟩, ?_⟩
    apply decide_eq_true
    exact h
  · rintro ⟨w, hw⟩
    have hv : n = w.value := of_decide_eq_true hw
    exact ⟨w.a, w.b, w.c, w.d, w.x, w.y, hv⟩

/-- Every entry of a passing list proves the original predicate at its position. -/
theorem checkFrom_sound {lo : ℕ} {ws : List Witness} (h : checkFrom lo ws = true)
    {n : ℕ} (hl : lo ≤ n) (hr : n < lo + ws.length) : A n := by
  induction ws generalizing lo with
  | nil => simp at hr; omega
  | cons w ws ih =>
    have hparts : w.check lo = true ∧ checkFrom (lo + 1) ws = true := by
      simpa [checkFrom] using h
    by_cases h0 : n = lo
    · subst n
      exact (witness_iff lo).mpr ⟨w, hparts.1⟩
    · apply ih hparts.2
      · omega
      · simp only [List.length_cons] at hr
        omega

/-- The finite certificate format is complete as well as sound, for exactly
the half-open interval of the specified length. -/
theorem interval_iff (lo count : ℕ) :
    (∀ n, lo ≤ n → n < lo + count → A n) ↔
      ∃ ws : List Witness, ws.length = count ∧ checkFrom lo ws = true := by
  constructor
  · induction count generalizing lo with
    | zero => intro _; exact ⟨[], rfl, rfl⟩
    | succ k ih =>
      intro h
      obtain ⟨w, hw⟩ := (witness_iff lo).mp (h lo (by omega) (by omega))
      obtain ⟨ws, hlen, hws⟩ := ih (lo + 1) (by
        intro n hn hn'
        exact h n (by omega) (by omega))
      exact ⟨w :: ws, by simp [hlen], by simp [checkFrom, hw, hws]⟩
  · rintro ⟨ws, rfl, h⟩ n hl hr
    exact checkFrom_sound h hl hr

end A308734Research
