import TruthSelections

namespace Erdos142Interval90.Boundary
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

def projected (word step : Nat) : Nat :=
  (((word <<< step) &&& (word <<< (2*step))) &&& (word <<< (3*step))) >>> 45

def bans (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => projected word (k+1) ||| bans word k

theorem projection_clear {s : Nat → Bool} (free : Free s 90) {j d : Nat} (pos : 0 < d)
    (inside : j < 22) (right : s (45+j) = true) :
    (projected (mask s 0 45) d).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [projected, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨⟨_,h1⟩,⟨_,h2⟩⟩,⟨room,h3⟩⟩ := hit
  have site (i : Nat) (occupied : (mask s 0 45).testBit i = true) : s i = true := by
    have lower := Nat.ge_two_pow_of_testBit occupied
    have small := mask_bounded s 0 45
    have valid : i < 45 := by
      by_cases yes : i < 45
      · exact yes
      · have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)
        omega
    simpa only [mask_testBit _ _ _ _ valid, Nat.zero_add] using occupied
  let a := 45+j-3*d
  exact free a d pos (by dsimp [a]; omega) (site _ h3)
    (by simpa only [show a+d = 45+j-2*d by dsimp [a]; omega] using site _ h2)
    (by simpa only [show a+2*d = 45+j-d by dsimp [a]; omega] using site _ h1)
    (by simpa only [show a+3*d = 45+j by dsimp [a]; omega] using right)

theorem bans_clear {s : Nat → Bool} (free : Free s 90) {j : Nat} (inside : j < 22)
    (right : s (45+j) = true) (k : Nat) : (bans (mask s 0 45) k).testBit j = false := by
  induction k with
  | zero => simp [bans]
  | succ k ih => simp only [bans, Nat.testBit_or, ih, Bool.or_false, projection_clear free (Nat.zero_lt_succ k) inside right]

def allowed (word : Nat) : Nat := (2^22-1) ^^^ (bans word 22 % 2^22)

theorem allowed_at {s : Nat → Bool} (free : Free s 90) {j : Nat} (inside : j < 22)
    (right : s (45+j) = true) : (allowed (mask s 0 45)).testBit j = true := by
  simp only [allowed, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  simp [inside, bans_clear free inside right]

end Erdos142Interval90.Boundary
