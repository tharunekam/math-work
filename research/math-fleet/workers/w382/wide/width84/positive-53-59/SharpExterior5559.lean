import SharpExterior5359
import NineExteriorSites

namespace Erdos142Interval90.SharpExterior5559
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known)
open Erdos142Interval90.InteriorCapacity (sum_blocks)
open Erdos142Interval90.ExteriorPartition (Excluded)
open Erdos142Interval90.ProtectedThinning (dominates)
open Erdos142Interval90.ReflectedExterior (Bounded reverseMask transport)

def required : Nat := 1063854721260873673741434935
def absent : Nat := 154742504910672534362390536
def otherRequired : Nat := 1141225973716209940922630203
def otherAbsent : Nat := 77371252455336267181195268

set_option maxHeartbeats 0
set_option maxRecDepth 131072

private theorem flip {l r : Nat} (h : Excluded r l otherRequired otherAbsent) :
    Excluded l r required absent := by
  have positives : reverseMask required = otherRequired := by decide +kernel
  have negatives : reverseMask absent = otherAbsent := by decide +kernel
  apply transport
  simpa only [positives,negatives] using h

/-- This exterior can have 24 points on the left. Its opposite half then has at most 16. -/
theorem upper_of_cases
    (l25 : Excluded 25 5 required absent) (r24 : Excluded 24 5 otherRequired otherAbsent)
    (l24 : Excluded 24 17 required absent)
    (l23 : Excluded 23 18 required absent) (r23 : Excluded 23 18 otherRequired otherAbsent)
    (l22 : Excluded 22 19 required absent) (r22 : Excluded 22 19 otherRequired otherAbsent)
    (l21 : Excluded 21 20 required absent) (r21 : Excluded 21 20 otherRequired otherAbsent)
    {s : Nat → Bool} (free : Free s 90) (known : Known s 90 required)
    (off : ∀ i < 90, absent.testBit i = true → s i = false) : count s 0 90 ≤ 40 := by
  have leftFixed : count required.testBit 0 45 = 5 := by decide +kernel
  have rightFixed : count required.testBit 45 45 = 5 := by decide +kernel
  have subset (i : Nat) (bit : required.testBit i = true) := (known i bit).2
  have minLeft := count_monotone subset 0 45
  have minRight := count_monotone subset 45 45
  have forbid {l r : Nat} (h : Excluded l r required absent) (hl : 5 ≤ l) (hr : 5 ≤ r) :
      ¬(l ≤ count s 0 45 ∧ r ≤ count s 45 45) := by
    rintro ⟨enoughL,enoughR⟩
    exact dominates h (by omega) (by omega) free enoughL enoughR known off
  have a := forbid l25 (by decide) (by decide)
  have b := forbid (flip r24) (by decide) (by decide)
  have c := forbid l24 (by decide) (by decide)
  have d := forbid l23 (by decide) (by decide)
  have e := forbid (flip r23) (by decide) (by decide)
  have f := forbid l22 (by decide) (by decide)
  have g := forbid (flip r22) (by decide) (by decide)
  have h := forbid l21 (by decide) (by decide)
  have k := forbid (flip r21) (by decide) (by decide)
  have split := sum_blocks s 0 45 45
  omega

/-- The two disjoint complete endpoint bounds imply the nine-positive-site upper bound. -/
theorem positive_of_exteriors
    (first : Bounded 40 SharpExterior5359.required SharpExterior5359.absent)
    (second : Bounded 40 required absent) {s : Nat → Bool}
    (free : Free s 90) (known : Known s 90 NineExteriorSites.seed) : count s 0 90 ≤ 40 := by
  rcases NineExteriorSites.split free known with ⟨present, missing⟩ | ⟨present, missing⟩
  · exact first s free present missing
  · exact second s free present missing

end Erdos142Interval90.SharpExterior5559
