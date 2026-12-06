import CentralCompatibility
import GroupedMask

namespace Erdos142Interval90.CentralCompatibility
open FourTermInterval FourTermInterval.Extrema

private def restricted (s : Nat → Bool) (word j : Nat) : Bool :=
  if j < 45 then s j else word.testBit (j-45)

private theorem high_bit {word j : Nat} (small : word < 2^45) (high : 45 ≤ j) :
    word.testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have reach := Nat.ge_two_pow_of_testBit hit
  have powers := Nat.pow_le_pow_right Nat.zero_lt_two high
  omega

/-- Deleting any of the specified right sites preserves the twenty-point left witness. -/
theorem Realizes.subset {parent word : Nat} (known : Realizes parent) (small : word < 2^45)
    (included : word &&& parent = word) : Realizes word := by
  obtain ⟨s,free,size,right⟩ := known
  have contained (i : Nat) (room : i < 90) (on : restricted s word i = true) : s i = true := by
    by_cases front : i < 45
    · simpa only [restricted,if_pos front] using on
    · have bit : word.testBit (i-45) = true := by simpa only [restricted,if_neg front] using on
      have base := congrArg (fun v : Nat => v.testBit (i-45)) included
      simp only [Nat.testBit_and,bit,Bool.true_and] at base
      rw [← right,mask_testBit s 45 45 (i-45) (by omega)] at base
      simpa only [show 45+(i-45)=i by omega] using base
  refine ⟨restricted s word, ?_, ?_, ?_⟩
  · intro a d pos last h0 h1 h2 h3
    exact free a d pos last (contained _ (by omega) h0) (contained _ (by omega) h1)
      (contained _ (by omega) h2) (contained _ last h3)
  · calc
      count (restricted s word) 0 45 = count s 0 45 := by
        apply GroupedMask.count_agree
        intro i _ hi
        exact if_pos (by omega)
      _ = 20 := size
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases inside : j < 45
    · rw [mask_testBit _ 45 45 j inside]
      simp only [restricted,if_neg (show ¬ 45+j < 45 by omega),show 45+j-45=j by omega]
    · rw [high_bit (mask_bounded _ 45 45) (by omega),high_bit small (by omega)]

/-- Each address returns a mask accompanied by an original 90-site witness. -/
structure Family where
  value : Nat → Nat
  valid : ∀ i, Realizes (value i)

def Family.leaf (word left : Nat) (checked : sample word left = true) : Family :=
  ⟨fun _ => word, fun _ => sample_sound checked⟩

def Family.join (cut : Nat) (a b : Family) : Family where
  value i := if i < cut then a.value i else b.value i
  valid i := by
    by_cases h : i < cut
    · simpa only [if_pos h] using a.valid i
    · simpa only [if_neg h] using b.valid i

def Covered (width forbidden a b : Nat) : Prop :=
  ∀ w, a ≤ w → w < b → w < 2^45 → PackedFree.check width w = true →
    forbidden.testBit w = false → Realizes w

def test (width forbidden : Nat) (family : Family) (word index : Nat) : Bool :=
  !(PackedFree.check width word) || forbidden.testBit word ||
    decide (word &&& family.value index = word)

theorem checked_slice {width forbidden a n : Nat} (family : Family) (pick : Nat → Nat)
    (checked : (List.range n).all (fun i => test width forbidden family (a+i) (pick i)) = true) :
    Covered width forbidden a (a+n) := by
  intro w lo hi small legal unmarked
  have q := List.all_eq_true.mp checked (w-a) (List.mem_range.mpr (by omega))
  rw [show a+(w-a)=w by omega] at q
  have sub : w &&& family.value (pick (w-a)) = w := by simpa [test,legal,unmarked] using q
  exact (family.valid _).subset small sub

theorem Covered.join {width forbidden a b c : Nat} (l : Covered width forbidden a b)
    (r : Covered width forbidden b c) : Covered width forbidden a c := by
  intro w lo hi small legal clear
  by_cases left : w < b
  · exact l w lo left small legal clear
  · exact r w (by omega) hi small legal clear

end Erdos142Interval90.CentralCompatibility
