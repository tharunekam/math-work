import CappedSearch

namespace FourTermInterval.ForwardCapped
open FourTermInterval.Capped

/-- A proved implication from selected bits to excluded bits. -/
structure Rule (width : Nat) where
  required : Nat
  excluded : Nat
  sound : ∀ selection : Nat → Bool, Free selection width →
    (∀ point, required.testBit point = true → selection point = true) →
    ∀ point, excluded.testBit point = true → selection point = false

def Rule.forward (width start step : Nat) (positive : 0 < step)
    (inside : start + 3*step < width) : Rule width where
  required := 2^start ||| 2^(start+step) ||| 2^(start+2*step)
  excluded := 2^(start+3*step)
  sound := by
    intro selection free selected point omitted
    have last : point = start+3*step := by
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at omitted
      omega
    apply Bool.eq_false_iff.mpr
    intro chosen
    apply free start step positive inside
    · apply selected start
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · apply selected (start+step)
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · apply selected (start+2*step)
      simp [Nat.testBit_or, Nat.testBit_two_pow]
    · simpa only [last] using chosen

/-- Store literal masks while retaining the original rule's proof. -/
def Rule.cached (row : Rule width) (required excluded : Nat)
    (same : row.required = required ∧ row.excluded = excluded) : Rule width where
  required := required
  excluded := excluded
  sound := by
    rcases same with ⟨rfl, rfl⟩
    exact row.sound

private theorem selected_of_subset {selection : Nat → Bool} {prior required : Nat}
    (subset : prior &&& required = required)
    (past : ∀ point, prior.testBit point = true → selection point = true) :
    ∀ point, required.testBit point = true → selection point = true := by
  intro point present
  have bit := congrArg (fun word : Nat => word.testBit point) subset
  simp only [Nat.testBit_and, present, Bool.and_true] at bit
  exact past point bit

def applyRule (prior banned : Nat) (row : Rule width) : Nat :=
  if prior &&& row.required = row.required then banned ||| row.excluded else banned

theorem applyRule_sound {selection : Nat → Bool} {width prior banned : Nat}
    (free : Free selection width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (row : Rule width) :
    ∀ point, (applyRule prior banned row).testBit point = true → selection point = false := by
  unfold applyRule
  split
  · rename_i subset
    intro point member
    rw [Nat.testBit_or, Bool.or_eq_true] at member
    rcases member with previous | added
    · exact empty point previous
    · exact row.sound selection free (selected_of_subset subset past) point added
  · exact empty

def propagate (prior : Nat) : List (Rule width) → Nat → Nat
  | [], banned => banned
  | row :: rows, banned => propagate prior rows (applyRule prior banned row)

theorem propagate_sound {selection : Nat → Bool} {width prior : Nat}
    (free : Free selection width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (rows : List (Rule width)) (banned : Nat)
    (empty : ∀ point, banned.testBit point = true → selection point = false) :
    ∀ point, (propagate prior rows banned).testBit point = true → selection point = false := by
  induction rows generalizing banned with
  | nil => exact empty
  | cons row rows ih =>
    exact ih (applyRule prior banned row) (applyRule_sound free past empty row)

/-- The table can contain any sound rules. Their proofs justify every exclusion. -/
def search (cap : Nat → Nat) (table : Nat → List (Rule width)) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, 0 => true
  | 0, _, _, _, _+1 => false
  | left+1, point, prior, banned, need+1 =>
    decide (need+1 ≤ cap (left+1)) &&
      (search cap table left (point+1) prior banned (need+1) ||
        (!banned.testBit point &&
          search cap table left (point+1) (prior ||| 2^point)
            (propagate (prior ||| 2^point) (table point) banned) need))


theorem reject_split {cap : Nat → Nat} {table : Nat → List (Rule width)}
    {left point prior banned need : Nat}
    (off : search cap table left (point+1) prior banned (need+1) = false)
    (on : search cap table left (point+1) (prior ||| 2^point)
      (propagate (prior ||| 2^point) (table point) banned) need = false) :
    search cap table (left+1) point prior banned (need+1) = false := by
  change (decide (need+1 ≤ cap (left+1)) &&
    (search cap table left (point+1) prior banned (need+1) ||
      (!banned.testBit point && search cap table left (point+1) (prior ||| 2^point)
        (propagate (prior ||| 2^point) (table point) banned) need))) = false
  rw [off, on]
  simp

theorem reject_blocked {cap : Nat → Nat} {table : Nat → List (Rule width)}
    {left point prior banned need : Nat}
    (blocked : banned.testBit point = true)
    (off : search cap table left (point+1) prior banned (need+1) = false) :
    search cap table (left+1) point prior banned (need+1) = false := by
  change (decide (need+1 ≤ cap (left+1)) &&
    (search cap table left (point+1) prior banned (need+1) ||
      (!banned.testBit point && search cap table left (point+1) (prior ||| 2^point)
        (propagate (prior ||| 2^point) (table point) banned) need))) = false
  rw [off, blocked]
  simp

theorem complete {cap : Nat → Nat} {selection : Nat → Bool} {width : Nat}
    (table : Nat → List (Rule width)) (free : Free selection width)
    (bounded : ∀ start length, start+length ≤ width → count selection start length ≤ cap length)
    (remaining start prior banned need : Nat) (inside : start+remaining ≤ width)
    (past : ∀ point, prior.testBit point = true → selection point = true)
    (empty : ∀ point, banned.testBit point = true → selection point = false)
    (enough : need ≤ count selection start remaining) :
    search cap table remaining start prior banned need = true := by
  induction remaining generalizing start prior banned need with
  | zero =>
    have noNeed : need = 0 := by
      simpa only [count] using Nat.eq_zero_of_le_zero enough
    simp only [noNeed, search]
  | succ remaining ih =>
    cases need with
    | zero => rfl
    | succ need =>
      have capacity : need+1 ≤ cap (remaining+1) :=
        Nat.le_trans enough (bounded start (remaining+1) inside)
      simp only [search, capacity, decide_true, Bool.true_and,
        Bool.or_eq_true, Bool.and_eq_true]
      cases chosen : selection start with
      | false =>
        left
        exact ih (start+1) prior banned (need+1) (by omega) past empty
          (by simpa [count, chosen] using enough)
      | true =>
        right
        have allowed : banned.testBit start = false := by
          apply Bool.eq_false_iff.mpr
          intro member
          have impossible := empty start member
          rw [chosen] at impossible
          contradiction
        refine ⟨by simp only [allowed, Bool.not_false], ?_⟩
        have nextPast : ∀ point, (prior ||| 2^start).testBit point = true →
            selection point = true := by
          intro point member
          rw [Nat.testBit_or, Bool.or_eq_true] at member
          rcases member with previous | added
          · exact past point previous
          · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at added
            have same : point = start := by omega
            simpa only [same] using chosen
        have nextEmpty := propagate_sound free nextPast (table start) banned empty
        apply ih (start+1) (prior ||| 2^start)
          (propagate (prior ||| 2^start) (table start) banned) need
          (by omega) nextPast nextEmpty
        simp only [count, chosen, if_true] at enough
        omega

theorem upper {capacities : List Nat} (known : CapsValid capacities) {bound : Nat}
    (table : Nat → List (Rule capacities.length))
    (checked : search (Capped.bound capacities) table capacities.length 0 0 0 (bound+1) = false) :
    ∀ selection : Nat → Bool, Free selection capacities.length →
      count selection 0 capacities.length ≤ bound := by
  intro selection free
  apply Nat.le_of_not_lt
  intro large
  have impossible := complete table free (bound_sound known free)
    capacities.length 0 0 0 (bound+1) (by omega) (by simp) (by simp) (by omega)
  rw [checked] at impossible
  contradiction

end FourTermInterval.ForwardCapped
