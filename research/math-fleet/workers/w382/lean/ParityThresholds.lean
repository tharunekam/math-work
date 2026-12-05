import Orientation

namespace Erdos142Interval90.Orientation

open FourTermInterval

/-- The four dense parity cases match the native fixed-even enumeration thresholds.
Each exclusion concerns the two counts in the original 90-position selector. -/
theorem upper_90_of_four_exclusions
    (cap : ∀ v : Nat → Bool, Free v 45 → count v 0 45 ≤ 24)
    (exclude : ∀ k ∈ [21,22,23,24], ∀ s : Nat → Bool, Free s 90 →
      k ≤ count (part s 0) 0 45 → 41-k ≤ count (part s 1) 0 45 → False)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply upper_90_of_dense_even _ free
  intro v hv dense
  apply Nat.le_of_not_lt
  intro large
  let e := count (part v 0) 0 45
  have upper : e ≤ 24 := cap _ (part_free (n:=45) (b:=0) hv (by decide))
  have low : 21 ≤ e := dense
  have listed : e ∈ [21,22,23,24] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have split := count_split v 0 45
  change count v 0 90 = e + count (part v 1) 0 45 at split
  exact exclude e listed v hv (Nat.le_refl e) (by omega)

#print axioms upper_90_of_four_exclusions
end Erdos142Interval90.Orientation
