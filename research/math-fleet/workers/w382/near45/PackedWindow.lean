import PackedFree
import PrefixCatalogue
import GroupedMask

namespace Erdos142Interval90.PackedWindow
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask Erdos142Interval90.TruthColumns

/-- A free selection passes the simultaneous check for every difference. -/
theorem passes {s : Nat → Bool} {n : Nat} (free : Free s n) : PackedFree.check n (mask s 0 n) = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases zero : d = 0
  · exact Or.inl zero
  · right
    apply Nat.eq_of_testBit_eq
    intro a
    simp only [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [PackedFree.aligned,Nat.testBit_and,Bool.and_eq_true,PackedFree.shift_at] at hit
    obtain ⟨⟨⟨p0,p1⟩,p2⟩,p3⟩ := hit
    have room : a+3*d < n := by
      apply Nat.lt_of_not_ge
      intro high
      have pow := Nat.pow_le_pow_right Nat.zero_lt_two high
      have bound := mask_bounded s 0 n
      have reach := Nat.ge_two_pow_of_testBit p3
      omega
    have selected (j : Nat) (inside : j < n) (on : (mask s 0 n).testBit j = true) : s j = true := by
      simpa only [mask_testBit s 0 n j inside,Nat.zero_add] using on
    exact free a d (by omega) room (selected _ (by omega) p0) (selected _ (by omega) p1)
      (selected _ (by omega) p2) (selected _ room p3)

def capped (m bound w : Nat) :=
  (List.range (2^m)).all (fun u => decide (count u.testBit 0 m ≤ bound) ||
    !(PackedFree.check (m+45) (u+2^m*w)))

set_option maxHeartbeats 1400000 in
theorem apply_cap {s : Nat → Bool} {m bound w : Nat} (free : Free s (m+45))
    (high : mask s m 45 = w) (checked : capped m bound w = true) : count s 0 m ≤ bound := by
  have ix := List.mem_range.mpr (mask_bounded s 0 m)
  unfold capped at checked
  have test := List.all_eq_true.mp checked (mask s 0 m) ix
  have same := PrefixCatalogue.mask_append s 0 m 45
  change mask s 0 (m+45) = mask s 0 m + 2^m * mask s m 45 at same
  have allowed := passes free
  rw [same,high] at allowed
  rcases Bool.or_eq_true_iff.mp test with within | impossible
  · have boundOn := of_decide_eq_true within
    have equal : count s 0 m = count (mask s 0 m).testBit 0 m := by
      apply count_agree
      intro i _ hi
      simpa only [Nat.zero_add] using (mask_testBit s 0 m i (by omega)).symm
    omega
  · simp [allowed] at impossible

def initial (m b : Nat) := (List.range (2^m)).all (fun u =>
  decide (count u.testBit 0 m ≤ b) || !(PackedFree.check m u))

set_option maxHeartbeats 1400000 in
theorem initial_upper {s : Nat → Bool} {m b : Nat} (free : Free s m) (ok : initial m b = true) :
    count s 0 m ≤ b := by
  unfold initial at ok
  have test := List.all_eq_true.mp ok (mask s 0 m) (List.mem_range.mpr (mask_bounded s 0 m))
  rcases Bool.or_eq_true_iff.mp test with within | impossible
  · have bound := of_decide_eq_true within
    have equal : count s 0 m = count (mask s 0 m).testBit 0 m := by
      apply count_agree
      intro i _ hi
      simpa only [Nat.zero_add] using (mask_testBit s 0 m i (by omega)).symm
    omega
  · simp [passes free] at impossible

end Erdos142Interval90.PackedWindow
