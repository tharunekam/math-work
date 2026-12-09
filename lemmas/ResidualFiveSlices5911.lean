import Init

/-! Combine independently evaluated contiguous slices of a bounded search. -/

namespace ResidualEffectiveBound

/-- The same enumeration in increasing order, restricted to starting index
`first` and exactly `count` indices. -/
def rangeSlice5911 (f : Nat → List α) (first count : Nat) : List α :=
  (List.range' first count).flatMap f

/-- Concatenating certificates for adjacent slices preserves their exact output,
including ordering and multiplicity. -/
theorem joinSlices5911 {f : Nat → List α} {first leftCount rightCount : Nat}
    {xs ys : List α} (left : rangeSlice5911 f first leftCount = xs)
    (right : rangeSlice5911 f (first + leftCount) rightCount = ys) :
    rangeSlice5911 f first (leftCount + rightCount) = xs ++ ys := by
  unfold rangeSlice5911 at *
  rw [← List.range'_append_1, List.flatMap_append, left, right]

/-- Recover the exact whole-range list once all adjacent leaves are joined. -/
theorem finishSlices5911 {f : Nat → List α} {count : Nat} {xs : List α}
    (joined : rangeSlice5911 f 0 count = xs) : (List.range count).flatMap f = xs := by
  rw [List.range_eq_range']
  exact joined

/-- Isolate one exponent when every earlier and later exponent has empty output. -/
theorem isolatedSlice5911 {f : Nat → List α} {index tail : Nat} {xs : List α}
    (before : rangeSlice5911 f 0 index = []) (atIndex : f index = xs)
    (after : rangeSlice5911 f (index + 1) tail = []) :
    (List.range ((index + 1) + tail)).flatMap f = xs := by
  have single : rangeSlice5911 f (0 + index) 1 = xs := by
    simpa [rangeSlice5911, List.range'] using atIndex
  have tail' : rangeSlice5911 f (0 + (index + 1)) tail = [] := by simpa using after
  apply finishSlices5911
  simpa using joinSlices5911 (joinSlices5911 before single) tail'

end ResidualEffectiveBound
