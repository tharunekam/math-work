import Std

/-! Conditional mandatory-site soundness and physical 4-AP propagation. -/
namespace OMA.Erdos142Mandatory

namespace FourTermInterval
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

end FourTermInterval

namespace Erdos142Interval90.PhysicalDecision
open FourTermInterval

/-- Every set bit denotes an actual selected site of the physical interval. -/
def Known (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i = true → i < 90 ∧ s i = true

/-- The fourth site of a progression can be any of its four positions. -/
def forced (w d : Nat) : Nat :=
  (((w >>> d) &&& (w >>> (2*d))) &&& (w >>> (3*d))) |||
  (((w <<< d) &&& (w >>> d)) &&& (w >>> (2*d))) |||
  (((w <<< (2*d)) &&& (w <<< d)) &&& (w >>> d)) |||
  (((w <<< (3*d)) &&& (w <<< (2*d))) &&& (w <<< d))

theorem forced_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    (i d : Nat) (inside : i < 90) (pos : 0 < d) (on : s i = true) :
    (forced w d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have shiftRight (k : Nat) : (w >>> k).testBit i = w.testBit (i+k) := by
    simp only [Nat.testBit_shiftRight,Nat.add_comm]
  simp only [forced,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    shiftRight,Nat.testBit_shiftLeft,decide_eq_true_eq] at hit
  rcases hit with ((a | b) | c) | d'
  · exact free i d pos (known _ a.2).1 on (known _ a.1.1).2 (known _ a.1.2).2 (known _ a.2).2
  · obtain ⟨⟨⟨first,point⟩,third⟩,last⟩ := b
    have eq1 : i-d+d=i := by omega
    have eq2 : i-d+2*d=i+d := by omega
    have eq3 : i-d+3*d=i+2*d := by omega
    apply free (i-d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using on
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,last⟩ := c
    have eq1 : i-2*d+d=i-d := by omega
    have eq2 : i-2*d+2*d=i := by omega
    have eq3 : i-2*d+3*d=i+d := by omega
    apply free (i-2*d) d pos (by rw [eq3]; exact (known _ last).1) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using on
    · simpa only [eq3] using (known _ last).2
  · obtain ⟨⟨⟨first,point⟩,⟨_,second⟩⟩,⟨_,third⟩⟩ := d'
    have eq1 : i-3*d+d=i-2*d := by omega
    have eq2 : i-3*d+2*d=i-d := by omega
    have eq3 : i-3*d+3*d=i := by omega
    apply free (i-3*d) d pos (by rwa [eq3]) (known _ point).2
    · simpa only [eq1] using (known _ second).2
    · simpa only [eq2] using (known _ third).2
    · simpa only [eq3] using on

def forbidden (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forced word (k+1) ||| forbidden word k

theorem forbidden_clear {s : Nat → Bool} (free : Free s 90) {w : Nat} (known : Known s w)
    {i : Nat} (inside : i < 90) (selected : s i = true) (k : Nat) :
    (forbidden w k).testBit i = false := by
  induction k with
  | zero => simp [forbidden]
  | succ k ih => simp only [forbidden,Nat.testBit_or,forced_clear free known i (k+1) inside
      (Nat.zero_lt_succ k) selected,ih,Bool.or_self]

theorem count_mono {s t : Nat → Bool} (a n : Nat)
    (supported : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi => supported i (by omega) (by omega))
    rw [count,count]
    cases hs : s a with
    | false => cases t a <;> simp <;> omega
    | true =>
      have ht := supported a (Nat.le_refl _) (by omega) hs
      simp only [ht,↓reduceIte]
      omega
end Erdos142Interval90.PhysicalDecision

namespace FourTermInterval.AvailabilityCatalogue
def available (width banned : Nat) : Nat := (2^width-1) ^^^ (banned % 2^width)
end FourTermInterval.AvailabilityCatalogue

namespace Erdos142Interval90.ImplicitTwelve
open FourTermInterval
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.PhysicalDecision

def Supports (s : Nat → Bool) (word : Nat) : Prop :=
  ∀ i, i < 90 → s i = true → word.testBit i = true

def permitted (on : Nat) : Nat := available 90 (forbidden on 29)

theorem supported {s : Nat → Bool} (free : Free s 90) {on : Nat} (held : Known s on) :
    Supports s (permitted on) := by
  intro i inside selected
  have clear := forbidden_clear free held inside selected 29
  simp [permitted,available,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,inside,clear]

end Erdos142Interval90.ImplicitTwelve

namespace FourTermInterval.GroupedMask
def Oracle (width : Nat) (cap : Nat → Nat) : Prop :=
  ∀ word, word < 2^width → ∀ selection : Nat → Bool, Free selection width →
    (∀ i < width, selection i = true → word.testBit i = true) →
    count selection 0 width ≤ cap word

end FourTermInterval.GroupedMask

namespace Erdos142Interval90.MandatoryCapacity
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Drop site i from a bounded support. All other sites in its interval are preserved. -/
def clear (width word i : Nat) := word &&& ((2^width-1) ^^^ 2^i)

private theorem still {s : Nat → Bool} {width word i : Nat}
    (support : ∀ j < width, s j = true → word.testBit j = true) (off : s i = false) :
    ∀ j < width, s j = true → (clear width word i).testBit j = true := by
  intro j room on
  have different : i ≠ j := by
    intro same
    subst j
    exact Bool.noConfusion (off.symm.trans on)
  simp [clear,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_of_ne different,support j room on,room]

/-- At a saturated local upper bound, a site is compulsory whenever its removal lowers the bound. -/
theorem required {s : Nat → Bool} {cap : Nat → Nat} {width word i : Nat}
    (oracle : Oracle width cap) (small : word < 2^width) (free : Free s width)
    (support : ∀ j < width, s j = true → word.testBit j = true)
    (saturated : count s 0 width = cap word) (drops : cap (clear width word i) < cap word) :
    s i = true := by
  cases chosen : s i
  · have inside : clear width word i < 2^width := Nat.lt_of_le_of_lt Nat.and_le_left small
    have lower := oracle _ inside s free (still support chosen)
    omega
  · rfl

/-- The bit mask can be obtained by direct score queries or a separately checked packed table. -/
def marks (cap : Nat → Nat) (width word : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => marks cap width word i ||| (if cap (clear width word i) < cap word then 2^i else 0)

theorem marked {s : Nat → Bool} {cap : Nat → Nat} {width word : Nat}
    (oracle : Oracle width cap) (small : word < 2^width) (free : Free s width)
    (support : ∀ j < width, s j = true → word.testBit j = true) (sat : count s 0 width = cap word)
    (n j : Nat) (hit : (marks cap width word n).testBit j = true) : s j = true := by
  induction n with
  | zero => simp [marks] at hit
  | succ i ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | last
    · exact ih old
    · by_cases drops : cap (clear width word i) < cap word
      · simp only [if_pos drops,Nat.testBit_two_pow,decide_eq_true_eq] at last
        subst j
        exact required oracle small free support sat drops
      · simp [drops] at last

/-- This form also applies to masks obtained by crossing several physical decompositions. -/
theorem global_required {s : Nat → Bool} {goal board i : Nat}
    (free : Free s 90) (support : Supports s board) (counter : goal < count s 45 45)
    (close_without : ∀ t : Nat → Bool, Free t 90 → Supports t (clear 90 board i) →
      count t 45 45 ≤ goal) : s i = true := by
  cases chosen : s i
  · have cut := close_without s free (still support chosen)
    omega
  · rfl

theorem combine_known {s : Nat → Bool} {old forced : Nat} (a : Known s old) (b : Known s forced) :
    Known s (old ||| forced) := by
  intro i hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h | h
  · exact a i h
  · exact b i h

theorem consistent {s : Nat → Bool} {word : Nat} (free : Free s 90) (held : Known s word) :
    word &&& forbidden word 29 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases yes : word.testBit i
  · simp [Nat.testBit_and,yes]
  · have known := held i yes
    simp [Nat.testBit_and,yes,forbidden_clear free held known.1 known.2 29]

/-- If all conditionally mandatory sites force a complete progression, the proposed excess is impossible. -/
theorem close {s : Nat → Bool} {goal old forced : Nat} (free : Free s 90) (held : Known s old)
    (needed : goal < count s 45 45 → Known s forced)
    (conflict : (old ||| forced) &&& forbidden (old ||| forced) 29 ≠ 0) : count s 45 45 ≤ goal := by
  apply Nat.le_of_not_lt
  intro counter
  exact conflict (consistent free (combine_known held (needed counter)))

end Erdos142Interval90.MandatoryCapacity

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


end Erdos142Interval90.MandatoryCapacity

end OMA.Erdos142Mandatory

#print axioms OMA.Erdos142Mandatory.Erdos142Interval90.MandatoryCapacity.certified_step
