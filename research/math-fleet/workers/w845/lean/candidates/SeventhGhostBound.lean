import OMAStatements.S_mo_151173

/-! The input word is in reverse chronological order. Its logarithmic
coefficients satisfy the integer recurrence obtained by multiplying
xF'/F by F and comparing coefficients. -/

namespace MathFleet.W845.Seventh

private abbrev RowState := List ℤ × List ℤ

private abbrev dotProduct (a g : List ℤ) : ℤ :=
  (List.zipWith (fun x y => x * y) a g).sum

private abbrev nextGhost (s : RowState) (b : Bool) : ℤ :=
  let sign : ℤ := if b then 1 else -1
  ((s.1.length + 1 : ℕ) : ℤ) * sign - dotProduct s.1 s.2

private abbrev advance (s : RowState) (b : Bool) : RowState :=
  ((if b then (1 : ℤ) else -1) :: s.1, s.2 ++ [nextGhost s b])

private abbrev row (w : List Bool) : RowState :=
  w.foldr (fun b t => advance t b) ([], [])

private abbrev permitted (s : RowState) : Bool :=
  let n := s.1.length
  let g := s.2.getLastD 0
  if n == 1 || n == 7 || n == 11 || n == 13 then g == 1
  else if n == 17 then g == -33 || g == 1 || g == 35
  else true

private abbrev compatible (w : List Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun b tail ok => ok && permitted (advance (row tail) b)) w

private def reachable : ℕ → List RowState
  | 0 => [([], [])]
  | n + 1 => (reachable n).flatMap fun s =>
      [advance s true, advance s false].filter permitted

private theorem reachable_word (w : List Bool) :
    compatible w = true → row w ∈ reachable w.length := by
  induction w with
  | nil => simp [row, reachable]
  | cons b w ih =>
    intro h
    have parts : compatible w = true ∧ permitted (advance (row w) b) = true := by
      simpa only [compatible, Bool.and_eq_true_iff] using h
    change advance (row w) b ∈ (reachable w.length).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨row w, ih parts.1, ?_⟩
    cases b <;> simp_all

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all_final_steps :
    (reachable 18).all (fun s =>
      decide ((-113 : ℤ) ≤ nextGhost s false) &&
      decide ((-113 : ℤ) ≤ nextGhost s true)) = true := by
  decide +kernel

/-- The first four isolated seventh-row ghost constraints and the three
possible seventeenth ghosts give a uniform bound at the nineteenth ghost. -/
theorem final_ghost_lower_bound :
    ∀ (w : List Bool), w.length = 18 → compatible w = true →
      ∀ b : Bool, (-113 : ℤ) ≤ nextGhost (row w) b := by
  intro w length_w hCompat b
  have mem := reachable_word w hCompat
  rw [length_w] at mem
  have both := (List.all_eq_true.mp all_final_steps) (row w) mem
  have split := Bool.and_eq_true_iff.mp both
  cases b with
  | false => exact of_decide_eq_true split.1
  | true => exact of_decide_eq_true split.2

end MathFleet.W845.Seventh
