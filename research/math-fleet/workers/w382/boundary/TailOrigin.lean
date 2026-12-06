import TruthSelections
import PhysicalTree

namespace Erdos142Interval90.Tail
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns
open Erdos142Interval90.UnitCover

def projected (word step : Nat) : Nat :=
  (((word <<< step) &&& (word <<< (2*step))) &&& (word <<< (3*step))) >>> 67

def bans (word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => projected word (k+1) ||| bans word k

theorem projection_clear {s : Nat → Bool} (free : Free s 90) {j d : Nat} (pos : 0 < d)
    (inside : j < 23) (right : s (67+j) = true) :
    (projected (mask s 0 67) d).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [projected, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨⟨_,h1⟩,⟨_,h2⟩⟩,⟨room,h3⟩⟩ := hit
  have site (i : Nat) (occupied : (mask s 0 67).testBit i = true) : s i = true := by
    have lower := Nat.ge_two_pow_of_testBit occupied
    have small := mask_bounded s 0 67
    have valid : i < 67 := by
      by_cases yes : i < 67
      · exact yes
      · have pow := Nat.pow_le_pow_right Nat.zero_lt_two (show 67 ≤ i by omega)
        omega
    simpa only [mask_testBit _ _ _ _ valid, Nat.zero_add] using occupied
  let a := 67+j-3*d
  exact free a d pos (by dsimp [a]; omega) (site _ h3)
    (by simpa only [show a+d = 67+j-2*d by dsimp [a]; omega] using site _ h2)
    (by simpa only [show a+2*d = 67+j-d by dsimp [a]; omega] using site _ h1)
    (by simpa only [show a+3*d = 67+j by dsimp [a]; omega] using right)

theorem bans_clear {s : Nat → Bool} (free : Free s 90) {j : Nat} (inside : j < 23)
    (right : s (67+j) = true) (k : Nat) : (bans (mask s 0 67) k).testBit j = false := by
  induction k with
  | zero => simp [bans]
  | succ k ih => simp only [bans, Nat.testBit_or, ih, Bool.or_false, projection_clear free (Nat.zero_lt_succ k) inside right]


def absentPrefix (word : Nat) := (2^67-1) ^^^ (word % 2^67)

def excluded (word : Nat) := absentPrefix word ||| ((bans word 33 % 2^23) <<< 67)

/-- A zero in a legal original progression supplies a checked child of the proof. -/
def Reason (yes no b j : Nat) : Prop :=
  yes.testBit j = true ∨ Upper yes (no ||| 2^j) b

theorem excludeRow {yes no b a d : Nat} (hd : 0 < d) (inside : a+3*d < 90)
    (h0 : Reason yes no b a) (h1 : Reason yes no b (a+d))
    (h2 : Reason yes no b (a+2*d)) (h3 : Reason yes no b (a+3*d)) : Upper yes no b := by
  intro s free chosen banned
  apply Classical.byContradiction
  intro tooMany
  have selected (i : Nat) (hi : i < 90) (why : Reason yes no b i) : s i = true := by
    rcases why with old | off
    · exact chosen i hi old
    · cases atSite : s i with
      | true => rfl
      | false =>
        exfalso
        apply tooMany
        apply off s free chosen
        intro j hj hit
        rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
        rcases hit with prev | singleton
        · exact banned j hj prev
        · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at singleton
          have eq : j = i := by omega
          simpa only [eq] using atSite
  exact free a d hd inside (selected _ (by omega) h0) (selected _ (by omega) h1)
    (selected _ (by omega) h2) (selected _ inside h3)

theorem originalCase {s : Nat → Bool} (free : Free s 90) {word b : Nat}
    (origin : mask s 0 67 = word) (upper : Upper word (excluded word) b) :
    count s 0 90 ≤ b := by
  have same (i : Nat) (hi : i < 67) : word.testBit i = s i := by
    rw [←origin]
    simpa only [Nat.zero_add] using mask_testBit s 0 67 i hi
  apply upper s free
  · intro i _ hit
    have lower := Nat.ge_two_pow_of_testBit hit
    have small := mask_bounded s 0 67
    have inside : i < 67 := by
      by_cases h : i < 67
      · exact h
      · have power := Nat.pow_le_pow_right Nat.zero_lt_two (show 67 ≤ i by omega)
        omega
    exact (same i inside).symm.trans hit
  · intro i hi hit
    simp only [excluded,Nat.testBit_or,Bool.or_eq_true_iff] at hit
    rcases hit with low | high
    · by_cases inside : i < 67
      · cases hs : s i with
        | false => rfl
        | true =>
          simp only [absentPrefix,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
            Nat.testBit_mod_two_pow] at low
          simp [inside,same i inside,hs] at low
      · simp only [absentPrefix,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
          Nat.testBit_mod_two_pow] at low
        simp [inside] at low
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at high
      obtain ⟨room,bit⟩ := high
      have within : i-67 < 23 := by omega
      cases hs : s i with
      | false => rfl
      | true =>
        have right : s (67+(i-67)) = true := by simpa only [show 67+(i-67)=i by omega] using hs
        have clear := bans_clear free within right 33
        rw [origin] at clear
        rw [Nat.testBit_mod_two_pow] at bit
        simp [within,clear] at bit

def Family (words : List Nat) : Prop := ∀ {s : Nat → Bool}, Free s 90 →
  mask s 0 67 ∈ words → count s 0 90 ≤ 40

theorem joinFamily {xs ys : List Nat} (x : Family xs) (y : Family ys) : Family (xs++ys) := by
  intro s free member
  rcases List.mem_append.mp member with left | right
  · exact x free left
  · exact y free right

end Erdos142Interval90.Tail
