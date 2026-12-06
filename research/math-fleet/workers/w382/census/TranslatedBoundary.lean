import PositiveContinuation
import Orientation

namespace Erdos142Interval90.TranslatedBoundary
open FourTermInterval FourTermInterval.GroupedMask

/-- A right-hand support bounds the first half of every free 90-site board. -/
def Obstructs (support limit : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 →
    (∀ j, support.testBit j = true → s (45+j) = true) → count s 0 45 ≤ limit

/-- An obstruction computed with its support on the left also applies in the
opposite orientation. The bit test records the original coordinates. -/
theorem of_reflected {anchor support limit : Nat} (small : anchor < 2^45)
    (mapping : (List.range 45).all (fun i => !anchor.testBit i || support.testBit (44-i)) = true)
    (known : ∀ s : Nat → Bool, Free s 90 →
      (∀ i, anchor.testBit i = true → s i = true) → count s 45 45 ≤ limit) :
    Obstructs support limit := by
  intro s legal selected
  have inside (i : Nat) (on : anchor.testBit i = true) : i < 45 := by
    have lower := Nat.ge_two_pow_of_testBit on
    by_cases hi : i < 45
    · exact hi
    · have power := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)
      omega
  have retained (i : Nat) (on : anchor.testBit i = true) : Orientation.reflect 90 s i = true := by
    have hi := inside i on
    have mapped := List.all_eq_true.mp mapping i (List.mem_range.mpr hi)
    rw [on] at mapped
    have yes : support.testBit (44-i) = true := mapped
    have selectedSite := selected (44-i) yes
    change s (90-1-i) = true
    rw [show 90-1-i = 45+(44-i) by omega]
    exact selectedSite
  have bound := known _ (Orientation.free_reflect legal) retained
  have equal : count (Orientation.reflect 90 s) 45 45 = count s 0 45 :=
    Orientation.count_reflect s 90 45 45 (by decide)
  exact equal ▸ bound

theorem of_continuation {anchor support : Nat} (small : anchor < 2^45)
    (mapping : (List.range 45).all (fun i => !anchor.testBit i || support.testBit (44-i)) = true)
    {weight : Nat → Nat → Nat → Nat} (valid : FourTermInterval.AvailabilityCatalogue.ValidScore 90 weight)
    (rows : Nat → List (FourTermInterval.ForwardCapped.Rule 90))
    (checked : Fibre21.continuation weight rows anchor = true) : Obstructs support 19 :=
  of_reflected small mapping (fun _ legal present =>
    Fibre21.right_le_of_support legal small present valid rows checked)

/-- Check a translated support against the actual 45 selected-site flags. -/
theorem present_of_mask {s : Nat → Bool} {word support center : Nat}
    (same : FourTermInterval.Extrema.mask s 0 45 = word) (small : support < 2^20)
    (checked : (List.range 20).all (fun j => !support.testBit j ||
      (decide (j < center ∧ center-1-j < 45) && word.testBit (center-1-j))) = true) :
    ∀ j, support.testBit j = true → j < center ∧ s (center-1-j) = true := by
  intro j on
  have low : j < 20 := by
    by_cases hi : j < 20
    · exact hi
    · have reaches := Nat.ge_two_pow_of_testBit on
      have power := Nat.pow_le_pow_right Nat.zero_lt_two (show 20 ≤ j by omega)
      omega
  have found := List.all_eq_true.mp checked j (List.mem_range.mpr low)
  rw [on] at found
  change (decide (j < center ∧ center-1-j < 45) && word.testBit (center-1-j)) = true at found
  obtain ⟨room, bit⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨first, sub⟩ := of_decide_eq_true room
  have position := FourTermInterval.Extrema.mask_testBit s 0 45 (center-1-j) sub
  rw [same, Nat.zero_add] at position
  exact ⟨first, position.symm.trans bit⟩

private def padded (s : Nat → Bool) (i : Nat) : Bool := decide (i < 90) && s i

private def facing (s : Nat → Bool) (center i : Nat) : Bool :=
  decide (i < center+45) && padded s (center+45-1-i)

private theorem facing_free {s : Nat → Bool} (legal : Free s 90) (center : Nat) :
    Free (facing s center) 90 := by
  intro a d pos _ h0 h1 h2 h3
  simp only [facing, padded, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2 h3
  let b := center+45-1-(a+3*d)
  have e0 : b+3*d = center+45-1-a := by dsimp [b]; omega
  have e1 : b+2*d = center+45-1-(a+d) := by dsimp [b]; omega
  have e2 : b+d = center+45-1-(a+2*d) := by dsimp [b]; omega
  exact legal b d pos (by rw [e0]; exact h0.2.1) h3.2.2
    (e2.symm ▸ h2.2.2) (e1.symm ▸ h1.2.2) (e0.symm ▸ h0.2.2)

/-- Move the same obstruction to a new center, reflecting its support and padding the far end. -/
theorem window {s : Nat → Bool} (legal : Free s 90) {support limit center : Nat}
    (known : Obstructs support limit) (room : center ≤ 90)
    (present : ∀ j, support.testBit j = true → j < center ∧ s (center-1-j) = true) :
    count (fun i => decide (i < 90) && s i) center 45 ≤ limit := by
  have within := known (facing s center) (facing_free legal center) (by
    intro j bit
    obtain ⟨inside, on⟩ := present j bit
    have position : center+45-1-(45+j) = center-1-j := by omega
    have src : center-1-j < 90 := by omega
    have dest : 45+j < center+45 := by omega
    simp only [facing, padded, position, decide_eq_true dest, decide_eq_true src, on, Bool.true_and])
  have same : count (facing s center) 0 45 = count (padded s) center 45 := by
    calc
      _ = count (Orientation.reflect (center+45) (padded s)) 0 45 := by
        apply count_agree
        intro i _ hi
        have before : i < center+45 := by omega
        simp only [facing, Orientation.reflect, decide_eq_true before, Bool.true_and]
      _ = _ := by
        have reversed := Orientation.count_reflect (padded s) (center+45) 0 45 (by omega)
        simpa only [Nat.zero_add, Nat.add_sub_cancel] using reversed
  exact same ▸ within

private theorem padded_count (s : Nat → Bool) (a n : Nat) (inside : a+n ≤ 90) :
    count (padded s) a n = count s a n := by
  apply count_agree
  intro i _ hi
  simp only [padded, decide_eq_true (show i < 90 by omega), Bool.true_and]

/-- Sliding the window left loses a suffix. Its population is paid for by the
equal-length block of selected left sites gained at the other end. -/
theorem earlier {s : Nat → Bool} (legal : Free s 90) {support limit center : Nat}
    (known : Obstructs support limit) (early : center ≤ 45)
    (present : ∀ j, support.testBit j = true → j < center ∧ s (center-1-j) = true)
    (ends : count s (45+center) (45-center) ≤ count s center (45-center)) :
    count s 45 45 ≤ limit := by
  have block : count (padded s) center 45 ≤ limit := window legal known (by omega) present
  rw [padded_count s center 45 (by omega)] at block
  have first := count_append s center (45-center) center
  have last := count_append s 45 center (45-center)
  rw [show 45-center+center = 45 by omega, show center+(45-center) = 45 by omega] at first
  rw [show center+(45-center) = 45 by omega] at last
  omega

/-- Sliding right preserves all right points if the skipped prefix is empty. -/
theorem later {s : Nat → Bool} (legal : Free s 90) {support limit center : Nat}
    (known : Obstructs support limit) (middle : 45 ≤ center) (room : center ≤ 90)
    (present : ∀ j, support.testBit j = true → j < center ∧ s (center-1-j) = true)
    (empty : count s 45 (center-45) = 0) : count s 45 45 ≤ limit := by
  have block : count (padded s) center 45 ≤ limit := window legal known room present
  have back := count_append (padded s) center (90-center) (center-45)
  rw [show 90-center+(center-45) = 45 by omega, padded_count s center (90-center) (by omega)] at back
  have split := count_append s 45 (center-45) (90-center)
  rw [show center-45+(90-center) = 45 by omega, show 45+(center-45) = center by omega] at split
  omega

end Erdos142Interval90.TranslatedBoundary
