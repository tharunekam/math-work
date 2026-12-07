import RankedTails

namespace Erdos142Interval90.PhysicalTailPool
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TruthColumns

/-- Index the physical suffixes whose bits occur in a truth table. A branch with
no selected suffixes contributes no indices. The width decreases at every call. -/
def decode : Nat → Nat → Pool
  | 0, v => if v.testBit 0 then single 0 else empty
  | n+1, v =>
    if v = 0 then empty
    else RankedTails.append (decode n (v % 2^(2^n))) (raise n (decode n (v >>> 2^n)))

theorem decode_contains (n v w : Nat) (within : w < 2^n) (hit : v.testBit w = true) :
    Occurs (decode n v) w := by
  induction n generalizing v w with
  | zero =>
    have zero : w = 0 := by simpa using within
    subst w
    simpa only [decode,hit,if_true] using
      (show Occurs (single 0) 0 from ⟨0,by decide,rfl⟩)
  | succ n ih =>
    have nonzero : v ≠ 0 := by
      intro e
      subst v
      simp at hit
    have step : 2^(n+1) = 2^n*2 := Nat.pow_succ 2 n
    rw [decode,if_neg nonzero]
    by_cases low : w < 2^n
    · apply occurs_left
      apply ih _ _ low
      simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨low,hit⟩
    · have offset : w-2^n < 2^n := by omega
      have shifted : (v >>> 2^n).testBit (w-2^n) = true := by
        rw [Nat.testBit_shiftRight]
        have a : 2^n + (w-2^n) = w := by omega
        have b : w-2^n + 2^n = w := by omega
        simpa only [a,b] using hit
      have occurs := occurs_right (decode n (v % 2^(2^n)))
        (occurs_raise n (ih _ _ offset shifted))
      have same : (w-2^n) ||| 2^n = w := by
        rw [Nat.or_two_pow_eq_add_of_lt offset]
        omega
      simpa only [same] using occurs

/-- The 23-site physical rows and the binary digit sum determine the entire suffix pool. -/
def family (k : Nat) : Pool := decode 23 (validMasks 23 k)

theorem family_contains {s : Nat → Bool} {k : Nat} (free : Free s 23) (size : count s 0 23 = k) :
    Occurs (family k) (mask s 0 23) :=
  decode_contains 23 _ _ (mask_bounded s 0 23) (valid_member free size)

end Erdos142Interval90.PhysicalTailPool
