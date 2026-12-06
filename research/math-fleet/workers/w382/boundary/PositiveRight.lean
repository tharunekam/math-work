import PhysicalSuffixSearch

namespace Erdos142Interval90.SuffixSearch
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue

/-- One physical subset of the first half can rule out the right-hand
population for every larger selection that contains it. -/
theorem suffix_of_contained {s : Nat → Bool} {left population : Nat}
    (free : Free s 90) (range : left < 2^45)
    (retained : ∀ i < 45, left.testBit i = true → s i = true)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rules : Nat → List (ForwardCapped.Rule 90))
    (checked : rightCheck weight rules population left = true) :
    count s 45 45 < 41-population := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨t, exactRight, subset⟩ := thin s 45 45 (41-population) enough
  let u : Nat → Bool := fun i => if i < 45 then s i else t i
  have included (i : Nat) (on : u i = true) : s i = true := by
    by_cases early : i < 45
    · simpa only [u, if_pos early] using on
    · exact subset i (by simpa only [u, if_neg early] using on)
  have legal : Free u 90 := by
    intro a d pos inside p0 p1 p2 p3
    exact free a d pos inside (included _ p0) (included _ p1) (included _ p2) (included _ p3)
  have exactSize : count u 45 45 = 41-population := by
    rw [← exactRight]
    apply count_agree
    intro i lo _
    simp only [u, if_neg (by omega : ¬ i < 45)]
  have past (i : Nat) (on : left.testBit i = true) : u i = true := by
    by_cases inside : i < 45
    · simpa only [u, if_pos inside] using retained i inside on
    · have off : left.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le range
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 45 ≤ i)))
      exact False.elim (Bool.noConfusion (on.symm.trans off))
  have impossible := AvailabilityCatalogue.complete rules legal (valid u legal) 45 45 left
    (PrefixCatalogue.bans rules left 45) 0 (41-population) (by decide) past
    (PrefixCatalogue.bans_sound rules legal past 45) exactSize.symm checked
  exact Bool.noConfusion impossible

theorem upper_of_contained {s : Nat → Bool} {left population : Nat}
    (free : Free s 90) (size : count s 0 45 = population) (small : population ≤ 40)
    (range : left < 2^45) (retained : ∀ i < 45, left.testBit i = true → s i = true)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rules : Nat → List (ForwardCapped.Rule 90))
    (checked : rightCheck weight rules population left = true) : count s 0 90 ≤ 40 := by
  have right := suffix_of_contained free range retained valid rules checked
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.SuffixSearch
