import HookContentPathSupport

/-! # Support and length of the candidate actually chosen by HC* -/

namespace TableauFleet

private theorem hcConsMap_length {head : Cell} {tail : Option (List Cell)}
    {path : List Cell} {n : ℕ} (h : tail.map (head :: ·) = some path)
    (ht : ∀ xs, tail = some xs → xs.length ≤ n + 1) : path.length ≤ (n+1)+1 := by
  cases eq : tail with
  | none => simp [eq] at h
  | some xs =>
    obtain rfl : head :: xs = path := by simpa [eq] using h
    simpa using Nat.succ_le_succ (ht xs eq)

theorem hcBackPath_length (s : Finset Cell) (t : HCGrid) (pivot : Cell)
    (fuel : ℕ) (start : Cell) (path : List Cell)
    (h : hcBackPath s t pivot fuel start = some path) : path.length ≤ fuel + 1 := by
  induction fuel generalizing start path with
  | zero =>
    by_cases hit : start = pivot
    · obtain rfl : [start] = path := by simpa [hcBackPath,hit] using h
      simp
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : start = pivot
    · obtain rfl : [start] = path := by simpa [hcBackPath,hit] using h
      simp
    by_cases bad : start.1 < pivot.1 ∨ start.2 < pivot.2
    · simp [hcBackPath,hit,bad] at h
    let left : Option ℤ :=
      if pivot.2 < start.2 then hcRead s t (start.1,start.2-1) else none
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
      apply hcConsMap_length (tail := hcBackPath s t pivot n (start.1,start.2-1))
        (head := start)
      · simpa only [ch] using reduced
      · exact ih _
    | down =>
      apply hcConsMap_length (tail := hcBackPath s t pivot n (start.1-1,start.2))
        (head := start)
      · simpa only [ch] using reduced
      · exact ih _

private theorem hcOptionMapM_all {α β : Type*} (f : α → Option β) (P : β → Prop)
    (each : ∀ a b, f a = some b → P b) (xs : List α) (ys : List β)
    (eq : xs.mapM f = some ys) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ([] : List β) = ys := by simpa using eq
    simp
  | cons a xs ih =>
    cases hf : f a with
    | none => simp [List.mapM_cons, hf] at eq
    | some b =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hf, ht] at eq
      | some tail =>
        obtain rfl : b :: tail = ys := by simpa [List.mapM_cons, hf, ht] using eq
        intro y hy
        rcases List.mem_cons.mp hy with rfl | htail
        · exact each a b hf
        · exact ih tail ht y htail

private theorem hcChoose_all (P : List Cell → Prop) (head : List Cell)
    (tail : List (List Cell)) (hh : P head) (ht : ∀ p ∈ tail, P p) :
    P (tail.foldl hcEarlierPath head) := by
  induction tail generalizing head with
  | nil => exact hh
  | cons a tail ih =>
    apply ih
    · have ha := ht a (by simp)
      unfold hcEarlierPath
      split <;> assumption
    · intro p hp; exact ht p (by simp [hp])

/-- The actual (ordered) candidate returned by HC* lies in the shape and has
at most `s.card + 2` vertices, regardless of the input entries. -/
theorem hcPickPath_supported (s : Finset Cell) (t h : HCGrid) (pivot : Cell)
    (path : List Cell) (eq : hcPickPath s t h pivot = some path) :
    (∀ c ∈ path, c ∈ s) ∧ path.length ≤ s.card + 2 := by
  let cells := (hcColumnOrder s).filter fun c =>
    decide (c.2 = pivot.2 ∧ pivot.1 ≤ c.1 ∧ h c ≤ 0)
  let scan : Cell → Option (List Cell) := fun c =>
    let start := (c.1,pivot.2 + (-(h c)).toNat)
    if start ∈ s then hcBackPath s t pivot (s.card + 1) start else none
  let good : List Cell → Prop := fun xs => (∀ c ∈ xs, c ∈ s) ∧ xs.length ≤ s.card + 2
  have each : ∀ a xs, scan a = some xs → good xs := by
    intro a xs e
    let start := (a.1,pivot.2 + (-(h a)).toNat)
    change (if start ∈ s then hcBackPath s t pivot (s.card + 1) start else none) = some xs at e
    by_cases mem : start ∈ s
    · have trace : hcBackPath s t pivot (s.card + 1) start = some xs := by
        simpa only [if_pos mem] using e
      exact ⟨hcBackPath_mem _ _ _ _ _ _ mem trace, hcBackPath_length _ _ _ _ _ _ trace⟩
    · simp only [if_neg mem] at e
  change (cells.mapM scan).bind (fun ps => match ps with
    | [] => none
    | p :: tail => some (tail.foldl hcEarlierPath p)) = some path at eq
  cases hm : cells.mapM scan with
  | none => simp [hm] at eq
  | some ps =>
    have hp := hcOptionMapM_all scan good each cells ps hm
    cases ps with
    | nil => simp [hm] at eq
    | cons p tail =>
      have chosen : tail.foldl hcEarlierPath p = path := by simpa [hm] using eq
      rw [← chosen]
      exact hcChoose_all good p tail (hp p (by simp)) (fun x hx => hp x (by simp [hx]))

end TableauFleet
