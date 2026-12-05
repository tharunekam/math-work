import PackingCheck

namespace Erdos142Interval90.BicliqueResiduals

open FourTermInterval FourTermInterval.Packing

private def outside (allowed : Nat) : List Nat :=
  (List.range 45).filter (fun i => !(allowed.testBit i))

private theorem bound_of_rows {s : Nat → Bool} {allowed b : Nat} (free : Free s 45)
    (contained : ∀ i, i < 45 → s i = true → allowed.testBit i = true)
    (rows : List (Nat × Nat)) (checked : check 45 b (.packing rows) [] (outside allowed) = true) :
    count s 0 45 ≤ b := by
  apply sound free (.packing rows) [] (outside allowed) (by simp) _ checked
  intro i hi
  obtain ⟨bounded, absent⟩ := List.mem_filter.mp hi
  have inside := List.mem_range.mp bounded
  refine ⟨inside, ?_⟩
  cases val : s i with
  | false => rfl
  | true => simp [contained i inside val] at absent

set_option maxHeartbeats 0
set_option maxRecDepth 16384

/-- The first exceptional mixed-compatible set has 18 positions and contains the progression 33,34,35,36. -/
theorem first_upper {s : Nat → Bool} (free : Free s 45)
    (h : ∀ i, i < 45 → s i = true → (23222149995602 : Nat).testBit i = true) :
    count s 0 45 ≤ 17 :=
  bound_of_rows free h [(33, 1)] (by decide +kernel)

/-- Two disjoint progressions 2,3,4,5 and 25,26,27,28 occur in the other 18-position set. -/
theorem second_upper {s : Nat → Bool} (free : Free s 45)
    (h : ∀ i, i < 45 → s i = true → (19976405385277 : Nat).testBit i = true) :
    count s 0 45 ≤ 16 :=
  bound_of_rows free h [(2, 1), (25, 1)] (by decide +kernel)

#print axioms first_upper
#print axioms second_upper

end Erdos142Interval90.BicliqueResiduals
