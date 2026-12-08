import Init

namespace BinaryCofactor53

/-- One complete wheel for the exclusions at 5, 7 and 13. -/
def wheelHit (n : Nat) : Nat :=
  if (n % 8 = 1 ∨ n % 8 = 3) ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 13 ≠ 0 then 1 else 0

/-- Number of surviving integers in the half-open interval [0,n). -/
def wheelCount : Nat → Nat
  | 0 => 0
  | n + 1 => wheelCount n + wheelHit n

theorem admissible_hits_wheel {m : Nat}
    (h : ∀ d : Nat, d ∣ m → d % 8 = 1 ∨ d % 8 = 3) : wheelHit m = 1 := by
  have hres := h m (Nat.dvd_refl m)
  have h5 : ¬ 5 ∣ m := by intro hd; have := h 5 hd; omega
  have h7 : ¬ 7 ∣ m := by intro hd; have := h 7 hd; omega
  have h13 : ¬ 13 ∣ m := by intro hd; have := h 13 hd; omega
  unfold wheelHit
  split
  · rfl
  · omega

theorem wheel_period (t r : Nat) : wheelHit (3640 * t + r) = wheelHit r := by
  unfold wheelHit
  simp [Nat.add_mod, Nat.mul_mod]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem wheel_total : wheelCount 3640 = 576 := by decide +kernel

theorem wheel_partial_blocks (t r : Nat) :
    wheelCount (3640*t + r) = wheelCount (3640*t) + wheelCount r := by
  induction r with
  | zero => simp [wheelCount]
  | succ r ih =>
    change wheelCount (3640*t+r) + wheelHit (3640*t+r) = wheelCount (3640*t) + (wheelCount r + wheelHit r)
    rw [ih, wheel_period, Nat.add_assoc]

theorem wheel_count (t r : Nat) : wheelCount (3640*t + r) = 576*t + wheelCount r := by
  have full (j : Nat) : wheelCount (3640*j) = 576*j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, wheel_partial_blocks, ih, wheel_total, Nat.mul_succ]
  rw [wheel_partial_blocks, full]

/-- Mark any family whose members obey the canonical odd-divisor residue restriction. -/
def intervalCount (marked : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => intervalCount marked start n + (if marked (start + n) then 1 else 0)

theorem interval_domination (marked : Nat → Bool)
    (allowed : ∀ m, marked m = true → ∀ d : Nat, d ∣ m → d % 8 = 1 ∨ d % 8 = 3)
    (start len : Nat) :
    intervalCount marked start len + wheelCount start ≤ wheelCount (start + len) := by
  induction len with
  | zero => simp [intervalCount]
  | succ n ih =>
    have step : (if marked (start + n) then 1 else 0) ≤ wheelHit (start + n) := by
      cases h : marked (start + n) with
      | false => exact Nat.zero_le _
      | true => rw [admissible_hits_wheel (allowed _ h)]; decide
    change intervalCount marked start n + _ + wheelCount start ≤
      wheelCount (start + n) + wheelHit (start + n)
    omega

theorem surviving_per_period (marked : Nat → Bool)
    (allowed : ∀ m, marked m = true → ∀ d : Nat, d ∣ m → d % 8 = 1 ∨ d % 8 = 3)
    (start : Nat) : intervalCount marked start 3640 ≤ 576 := by
  have h := interval_domination marked allowed start 3640
  have one : wheelCount (start + 3640) = wheelCount start + 576 := by
    let t := start / 3640
    let r := start % 3640
    have h0 : start = 3640*t+r := by dsimp [t,r]; omega
    have h1 : start + 3640 = 3640*(t+1)+r := by omega
    rw [h1, wheel_count, h0, wheel_count]
    omega
  omega

#print axioms admissible_hits_wheel
#print axioms wheel_count
#print axioms surviving_per_period

end BinaryCofactor53
