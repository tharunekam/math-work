import PackedLeftVisit
import PhysicalTailPool

namespace Erdos142Interval90.LeftTwentyOne
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.PackedLeft
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns

/-- Check the 22-site prefix for a fixed rank of the 23-site suffix. -/
def checkRank (test : Nat → Bool) (k : Nat) : Bool :=
  let p := PhysicalTailPool.family k
  visit p (rules p) test 22 0 (21-k) (2^p.length-1)

private theorem joined {s : Nat → Bool} {front suffix : Nat} (held : Known s front)
    (tail : suffix = mask s 22 23) : Known s (front ||| (suffix <<< 22)) := by
  intro i hit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with old | ⟨ge,bit⟩
  · exact held i old
  · rw [tail] at bit
    by_cases small : i-22 < 23
    · rw [mask_testBit s 22 23 (i-22) small] at bit
      exact ⟨by omega,by simpa only [show 22+(i-22)=i by omega] using bit⟩
    · have bound := mask_bounded s 22 23
      have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ i-22 by omega)))
      exact False.elim (Bool.noConfusion (bit.symm.trans zero))

theorem rank_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (k : Nat) (size : count s 22 23 = k) (test : Nat → Bool) {P : Prop}
    (finish : ∀ w, Known s w → test w = true → P) (checked : checkRank test k = true) : P := by
  let p := PhysicalTailPool.family k
  let t := fun j => s (22+j)
  have legal : Free t 23 := by
    intro a d pos room h q r z
    exact free (22+a) d pos (by omega) h
      (by simpa only [t,Nat.add_assoc] using q) (by simpa only [t,Nat.add_assoc] using r)
      (by simpa only [t,Nat.add_assoc] using z)
  have total : count t 0 23 = k := by simpa only [t,count_translate,Nat.add_zero] using size
  obtain ⟨id,inside,word⟩ := PhysicalTailPool.family_contains legal total
  have tail : p.word id = mask s 22 23 := by
    simpa only [t,TwoBlockCensus.shift_mask,Nat.add_zero] using word
  have countSum := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at countSum
  apply visit_sound inside free tail (rules p) test _ 22 0 (21-k) _
    (by decide) _ (by omega) _ checked
  · intro front held yes
    exact finish _ (joined held tail) yes
  · intro i b
    simp at b
  · simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside

/-- Each rank is independently checkable and sufficient for the selections in its domain. -/
theorem covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : ∀ k, 8 ≤ k → k ≤ 14 → checkRank test k = true) : P := by
  let k := count s 22 23
  have front : count s 0 22 ≤ 13 := bound_sound ForwardCap44.all free 0 22 (by decide)
  have hi : k ≤ 14 := bound_sound ForwardCap44.all free 22 23 (by decide)
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + k at split
  exact rank_covers free left k rfl test finish (checked k (by omega) hi)

/-- A single closed Boolean check may be used in place of the seven rank receipts. -/
def checkAll (test : Nat → Bool) : Bool := (List.range' 8 7).all (checkRank test)

theorem all_covers {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (test : Nat → Bool) {P : Prop} (finish : ∀ w, Known s w → test w = true → P)
    (checked : checkAll test = true) : P := by
  apply covers free left test finish
  intro k lo hi
  apply List.all_eq_true.mp checked k
  exact List.mem_range'_1.mpr ⟨lo,by omega⟩

#print axioms covers
end Erdos142Interval90.LeftTwentyOne
