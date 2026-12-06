import AvailabilityCatalogue
import PrefixCatalogue
import TruthSelections

namespace Erdos142Interval90.SuffixSearch

open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open FourTermInterval.AvailabilityCatalogue FourTermInterval.GroupedMask

/-- End each partition at the physical right endpoint. In a 45-site suffix,
the first block has length 22 and the last has length 23. -/
def chunks (n : Nat) : List Nat :=
  if n ≤ 23 then [n] else if n ≤ 46 then [n-23,23]
  else if n ≤ 69 then [n-46,23,23] else [n-69,23,23,23]

theorem chunks_sum (n : Nat) (_ : n ≤ 90) : (chunks n).sum = n := by
  unfold chunks
  split <;> (try split) <;> (try split) <;> simp <;> omega

theorem chunks_small (n : Nat) (within : n ≤ 90) (k : Nat) (member : k ∈ chunks n) : k ≤ 23 := by
  unfold chunks at member
  split at member <;> (try split at member) <;> (try split at member) <;> simp at member <;> omega

def score (cap : Nat → Nat) (start length banned : Nat) : Nat :=
  cost cap (available 90 banned) start (chunks length)

theorem score_valid {cap : Nat → Nat} (oracle : Oracle 23 cap) : ValidScore 90 (score cap) :=
  masked_valid oracle chunks chunks_sum chunks_small

def simpleCap (word : Nat) : Nat := min 14 (count word.testBit 0 23)

theorem simpleCap_valid (interval : ∀ s : Nat → Bool, Free s 23 → count s 0 23 ≤ 14) :
    Oracle 23 simpleCap := by
  intro word _ s free subset
  exact Nat.le_min.mpr ⟨interval s free, MaskCapacity.count_le_on 0 23
    (fun i _ inside on => subset i (by omega) on)⟩

def rightCheck (weight : Nat → Nat → Nat → Nat)
    (rules : Nat → List (ForwardCapped.Rule 90)) (population left : Nat) : Bool :=
  AvailabilityCatalogue.classify weight (fun _ => false) rules 45 45 left
    (PrefixCatalogue.bans rules left 45) 0 (41-population)

/-- Preserve the 45 fixed sites while thinning the other 45 to the exact
population demanded by the Boolean checker. -/
theorem right_bound {s : Nat → Bool} {left population : Nat}
    (free : Free s 90) (origin : mask s 0 45 = left) (size : count s 0 45 = population)
    (small : population ≤ 40) {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rules : Nat → List (ForwardCapped.Rule 90)) (checked : rightCheck weight rules population left = true) :
    count s 0 90 ≤ 40 := by
  apply Nat.le_of_not_lt
  intro large
  have splitCount : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  obtain ⟨t, exactRight, subset⟩ := thin s 45 45 (41-population) (by omega)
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
  have range : left < 2^45 := by
    rw [← origin]
    exact Erdos142Interval90.TruthColumns.mask_bounded s 0 45
  have past (i : Nat) (on : left.testBit i = true) : u i = true := by
    by_cases inside : i < 45
    · have bit := mask_testBit s 0 45 i inside
      rw [origin, Nat.zero_add] at bit
      simpa only [u, if_pos inside] using bit.symm.trans on
    · have off : left.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le range
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 45 ≤ i)))
      exact False.elim (Bool.noConfusion (on.symm.trans off))
  have impossible := AvailabilityCatalogue.complete rules legal (valid u legal) 45 45 left
    (PrefixCatalogue.bans rules left 45) 0 (41-population) (by decide) past
    (PrefixCatalogue.bans_sound rules legal past 45) exactSize.symm checked
  exact Bool.noConfusion impossible

/-- One finite equality proves the bound for every original set having the
specified first-half population, with no external catalogue premise. -/
theorem population_bound {cs : List Nat} {population : Nat} (known : CapsValid cs)
    (small : population ≤ 40) {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (front : Nat → List (ForwardCapped.Rule 45)) (rules : Nat → List (ForwardCapped.Rule 90))
    (checked : ForwardCatalogue.classify (bound cs) (rightCheck weight rules population)
      front 45 0 0 0 0 population = true)
    {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = population) : count s 0 90 ≤ 40 := by
  have short : Free s 45 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos (by omega) p0 p1 p2 p3
  have hit := ForwardCatalogue.complete front short (bound_sound known short)
    45 0 0 0 0 population (by decide) (by simp) (by simp) size.symm checked
  apply right_bound free rfl size small valid rules
  simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using hit

end Erdos142Interval90.SuffixSearch
