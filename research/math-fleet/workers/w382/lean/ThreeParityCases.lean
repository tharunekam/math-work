import Orientation
import Extrema

namespace Erdos142Interval90.Orientation
open FourTermInterval FourTermInterval.Extrema

/-- Any 24-point even side belongs to one of the two sharp fibers, provided
the ordinary 45-position extremizer classification is available. -/
theorem at_most_39_of_dense_fiber
    (classify : ∀ v : Nat → Bool, Free v 45 →
      count v 0 45 ≤ 23 ∨ mask v 0 45 = 31804531573431 ∨ mask v 0 45 = 32608170874599)
    (first : ∀ v : Nat → Bool, Free v 90 → mask (part v 0) 0 45 = 31804531573431 → count v 0 90 ≤ 39)
    (second : ∀ v : Nat → Bool, Free v 90 → mask (part v 0) 0 45 = 32608170874599 → count v 0 90 ≤ 39)
    {s : Nat → Bool} (free : Free s 90) (dense : 24 ≤ count (part s 0) 0 45) :
    count s 0 90 ≤ 39 := by
  rcases classify (part s 0) (part_free (n:=45) (b:=0) free (by decide)) with small | h | h
  · omega
  · exact first s free h
  · exact second s free h

/-- After removing both extreme fibers, only exact even populations 21, 22
and 23 can occur in a putative counterexample with its denser side even. -/
theorem upper90_of_three_exact_cases
    (extreme : ∀ v : Nat → Bool, Free v 90 → 24 ≤ count (part v 0) 0 45 → count v 0 90 ≤ 39)
    (exclude : ∀ k ∈ [21,22,23], ∀ v : Nat → Bool, Free v 90 →
      count (part v 0) 0 45 = k → 41-k ≤ count (part v 1) 0 45 → False)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply upper_90_of_dense_even _ free
  intro v hv dense
  by_cases large : 24 ≤ count (part v 0) 0 45
  · exact Nat.le_trans (extreme v hv large) (by decide)
  · apply Nat.le_of_not_lt
    intro counter
    let k := count (part v 0) 0 45
    have listed : k ∈ [21,22,23] := by
      dsimp [k]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have split := count_split v 0 45
    change count v 0 90 = k + count (part v 1) 0 45 at split
    exact exclude k listed v hv rfl (by omega)

#print axioms at_most_39_of_dense_fiber
#print axioms upper90_of_three_exact_cases
end Erdos142Interval90.Orientation
