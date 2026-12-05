import FormalConjectures.Other.Rule30
import Mathlib.Data.ZMod.Basic

/-! A period-seven spatial pattern and its finite truncations obstruct strict radius separation at odd temporal lags. -/

namespace W51.StripeObstruction

/-- Four successive rows on the spatial ring of length seven.
Bit j corresponds to site j, increasing to the right. -/
def stripe (t : ZMod 4) (i : ZMod 7) : Bool :=
  let mask : ℕ := match t.val with
    | 0 => 1
    | 1 => 67
    | 2 => 100
    | _ => 63
  mask.testBit i.val

theorem ring_rule : ∀ (t : ZMod 4) (i : ZMod 7),
    stripe (t+1) i = xor (stripe t (i-1)) (stripe t i || stripe t (i+1)) := by decide

def line (t : ℕ) (i : ℤ) := stripe (t : ZMod 4) (i : ZMod 7)

theorem line_succ (t : ℕ) (i : ℤ) : line (t+1) i = Rule30.step (line t) i := by
  simpa only [line, Rule30.step, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_sub,
    Int.cast_one] using ring_rule (t : ZMod 4) (i : ZMod 7)

private theorem ring_east : ∀ t a : ZMod 4,
    stripe (t + (2*a+1)) 1 ≠ stripe t 1 := by decide

/-- At every positive odd lag, the first eastern discrepancy is already
at the first site at every tick. A strictly nearer western site is impossible. -/
theorem east_differs_every_odd_lag (t a : ℕ) : line (t + (2*a+1)) 1 ≠ line t 1 := by
  simpa only [line, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_one] using
    ring_east (t : ZMod 4) (a : ZMod 4)

private theorem ring_center : ∀ a : ZMod 4,
    stripe (2+(2*a+1)) 0 ≠ stripe 2 0 := by decide

/-- Nevertheless the center differs at every odd lag at arbitrarily
late ticks. The displayed comparison starts in phase two. -/
theorem center_differs_cofinally_odd (a N : ℕ) :
    ∃ t ≥ N, line (t+(2*a+1)) 0 ≠ line t 0 := by
  refine ⟨4*N+2, by omega, ?_⟩
  have h4 : (4 : ZMod 4) = 0 := by decide
  simpa only [line, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, h4,
    zero_mul, zero_add] using ring_center (a : ZMod 4)

def evol (row : ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => row
  | t+1 => Rule30.step (evol row t)

def cut (R : ℕ) (i : ℤ) : Bool :=
  if -(R : ℤ) ≤ i ∧ i ≤ (R : ℤ) then line 0 i else false

/-- The finite truncation agrees with the ring throughout its forward
interior cone. -/
theorem finite_cone (R t : ℕ) (i : ℤ)
    (left : -(R : ℤ)+(t : ℤ) ≤ i) (right : i ≤ (R : ℤ)-(t : ℤ)) :
    evol (cut R) t i = line t i := by
  induction t generalizing i with
  | zero =>
    change cut R i = _
    simp only [cut, if_pos (show -(R : ℤ) ≤ i ∧ i ≤ (R : ℤ) by constructor <;> omega)]
  | succ t ih =>
    rw [line_succ]
    change xor (evol (cut R) t (i-1)) (evol (cut R) t i || evol (cut R) t (i+1)) =
      xor (line t (i-1)) (line t i || line t (i+1))
    rw [ih (i-1) (by omega) (by omega), ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

/-- For an arbitrary duration H a finite seed keeps differing at its
immediate eastern neighbor on each consecutive pair, while its center
already has a consecutive discrepancy in the same finite simulation. -/
theorem finite_odd_obstruction (H : ℕ) :
    (∀ t ≤ H, evol (cut (7*(H+4))) (t+1) 1 ≠ evol (cut (7*(H+4))) t 1) ∧
    evol (cut (7*(H+4))) 3 0 ≠ evol (cut (7*(H+4))) 2 0 := by
  constructor
  · intro t ht
    rw [finite_cone _ (t+1) 1 (by omega) (by omega), finite_cone _ t 1 (by omega) (by omega)]
    exact east_differs_every_odd_lag t 0
  · rw [finite_cone _ 3 0 (by omega) (by omega), finite_cone _ 2 0 (by omega) (by omega)]
    decide

end W51.StripeObstruction
