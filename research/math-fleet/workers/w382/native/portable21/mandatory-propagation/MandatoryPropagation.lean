import MandatoryCapacity

namespace Erdos142Interval90.MandatoryCapacity
open FourTermInterval Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- A positive check bounds the opposite half on every physical selection supported by its board. -/
def Sound (goal : Nat) (cut : Nat → Bool) : Prop :=
  ∀ (s : Nat → Bool) (board : Nat), Free s 90 → Supports s board →
    cut board = true → count s 45 45 ≤ goal

/-- Recheck each suggested site by deleting it and invoking a sound physical cutoff. -/
def certify (cut : Nat → Bool) (board proposed : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let site := 45+n
    certify cut board proposed n |||
      (if proposed.testBit site && cut (clear 90 board site) then 2^site else 0)

theorem certified {s : Nat → Bool} {goal board : Nat} {cut : Nat → Bool}
    (sound : Sound goal cut) (free : Free s 90) (support : Supports s board)
    (counter : goal < count s 45 45) (proposed n : Nat) (room : n ≤ 45) :
    Known s (certify cut board proposed n) := by
  induction n with
  | zero =>
    intro j hit
    simp [certify] at hit
  | succ i ih =>
    intro j hit
    rw [certify,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with before | last
    · exact ih (by omega) j before
    · by_cases active : (proposed.testBit (45+i) && cut (clear 90 board (45+i))) = true
      · simp only [if_pos active,Nat.testBit_two_pow,decide_eq_true_eq] at last
        subst j
        have forced : s (45+i) = true := global_required (i:=45+i) free support counter
          (fun t legal allowed => sound t _ legal allowed (Bool.and_eq_true.mp active).2)
        exact ⟨by omega,forced⟩
      · simp [active] at last

/-- Close on a forbidden progression, or continue with all forced sites known and their bans applied. -/
def step (next : Nat → Nat → Bool) (old board forced : Nat) : Bool :=
  let joined := old ||| forced
  decide (joined &&& forbidden joined 29 ≠ 0) || next joined (board &&& permitted joined)

theorem step_sound {s : Nat → Bool} {goal old board forced : Nat} {next : Nat → Nat → Bool}
    (free : Free s 90) (held : Known s old) (support : Supports s board)
    (needed : goal < count s 45 45 → Known s forced)
    (resume : ∀ known available, Known s known → Supports s available →
      next known available = true → count s 45 45 ≤ goal)
    (ok : step next old board forced = true) : count s 45 45 ≤ goal := by
  apply Nat.le_of_not_lt
  intro counter
  let joined := old ||| forced
  have present : Known s joined := combine_known held (needed counter)
  have safe : joined &&& forbidden joined 29 = 0 := consistent free present
  have rest : next joined (board &&& permitted joined) = true := by
    change (decide (joined &&& forbidden joined 29 ≠ 0) || next joined (board &&& permitted joined)) = true at ok
    simpa [safe] using ok
  have remaining : Supports s (board &&& permitted joined) := by
    intro i inside on
    rw [Nat.testBit_and,support i inside on,supported free present i inside on] <;> decide
  exact (Nat.not_lt_of_ge (resume _ _ present remaining rest)) counter

theorem certified_step {s : Nat → Bool} {goal old board proposed : Nat}
    {cut : Nat → Bool} {next : Nat → Nat → Bool} (sound : Sound goal cut)
    (free : Free s 90) (held : Known s old) (support : Supports s board)
    (resume : ∀ known available, Known s known → Supports s available →
      next known available = true → count s 45 45 ≤ goal)
    (ok : step next old board (certify cut board proposed 45) = true) : count s 45 45 ≤ goal :=
  step_sound free held support (fun h => certified sound free support h proposed 45 (by decide)) resume ok

#print axioms certified_step
end Erdos142Interval90.MandatoryCapacity
