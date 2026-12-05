import HookContentTrace

/-! # Support of successful inverse hook–content paths -/

namespace TableauFleet

private theorem hcRead_isSome (s : Finset Cell) (t : HCGrid) (c : Cell) :
    (hcRead s t c).isSome = true ↔ c ∈ s := by
  by_cases h : c ∈ s <;> simp [hcRead, h]

private theorem hcBack_leftPresent {left upper : Option ℤ}
    (ch : hcBackwardChoice left upper = .right) : left.isSome = true := by
  cases left with
  | none => cases upper <;> simp [hcBackwardChoice] at ch
  | some x => rfl

private theorem hcBack_upperPresent {left upper : Option ℤ}
    (ch : hcBackwardChoice left upper = .down) : upper.isSome = true := by
  cases upper with
  | none => cases left <;> simp [hcBackwardChoice] at ch
  | some y => rfl

private theorem hcCheckedStep_mem {s : Finset Cell} {t : HCGrid} {a : Cell}
    {allowed : Prop} [Decidable allowed]
    (h : (if allowed then hcRead s t a else none).isSome = true) : a ∈ s := by
  by_cases yes : allowed
  · exact (hcRead_isSome _ _ _).mp (by simpa [yes] using h)
  · simp [yes] at h

private theorem hcConsMap_mem {s : Finset Cell} {head : Cell} {tail : Option (List Cell)}
    {path : List Cell} (h : tail.map (head :: ·) = some path) (hh : head ∈ s)
    (ht : ∀ xs, tail = some xs → ∀ z ∈ xs, z ∈ s) : ∀ z ∈ path, z ∈ s := by
  cases eq : tail with
  | none => simp [eq] at h
  | some xs =>
    have same : head :: xs = path := by simpa [eq] using h
    subst path
    intro z hz
    rcases List.mem_cons.mp hz with rfl | member
    · exact hh
    · exact ht xs eq z member

/-- Every successfully traced candidate path stays in the diagram. This only
assumes that its first cell is present, independently of any order condition
or of how the entries are extended outside the diagram. -/
theorem hcBackPath_mem (s : Finset Cell) (t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (start : Cell) (path : List Cell) (hs : start ∈ s)
    (h : hcBackPath s t pivot fuel start = some path) : ∀ z ∈ path, z ∈ s := by
  induction fuel generalizing start path with
  | zero =>
    by_cases hit : start = pivot
    · have eq : [start] = path := by simpa [hcBackPath, hit] using h
      subst path
      simpa using hs
    · simp [hcBackPath, hit] at h
  | succ n ih =>
    by_cases hit : start = pivot
    · have eq : [start] = path := by simpa [hcBackPath, hit] using h
      subst path
      simpa using hs
    by_cases bad : start.1 < pivot.1 ∨ start.2 < pivot.2
    · simp [hcBackPath, hit, bad] at h
    let left : Option ℤ :=
      if pivot.2 < start.2 then hcRead s t (start.1, start.2-1) else none
    let upper : Option ℤ :=
      if 0 < start.1 then hcRead s t (start.1-1,start.2) else none
    have reduced : (match hcBackwardChoice left upper with
        | .stop => none
        | .right => (hcBackPath s t pivot n (start.1,start.2-1)).map (start :: ·)
        | .down => (hcBackPath s t pivot n (start.1-1,start.2)).map (start :: ·)) = some path := by
      simpa only [hcBackPath, if_neg hit, if_neg bad] using h
    cases ch : hcBackwardChoice left upper with
    | stop =>
      have impossible : (none : Option (List Cell)) = some path := by
        simpa only [ch] using reduced
      contradiction
    | right =>
      have memLeft := hcCheckedStep_mem (hcBack_leftPresent ch)
      apply hcConsMap_mem (head := start) (tail := hcBackPath s t pivot n (start.1,start.2-1))
        (path := path) _ hs
      · intro xs eq; exact ih _ _ memLeft eq
      · simpa only [ch] using reduced
    | down =>
      have memUpper := hcCheckedStep_mem (hcBack_upperPresent ch)
      apply hcConsMap_mem (head := start) (tail := hcBackPath s t pivot n (start.1-1,start.2))
        (path := path) _ hs
      · intro xs eq; exact ih _ _ memUpper eq
      · simpa only [ch] using reduced

end TableauFleet
