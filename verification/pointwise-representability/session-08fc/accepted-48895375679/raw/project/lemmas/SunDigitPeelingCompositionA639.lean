module
prelude
public import lemmas.SunDigitPeelingA639
import Init.Omega

/-!
# Nonuniform exclusion budgets and successive digit extensions

The first two theorems allow different finite capacities for the constraints.
The remaining statements connect successive applications of the single-digit
bound to an explicit list of complete assignments, their distinctness, and
their actual satisfaction of every constraint along the construction.

This module concerns finite counting only.  Validity of a concrete arithmetic
schedule, the core certificate, and CRT reconstruction are separate obligations.
Session: sess-20261210-0037-a639.
-/

public section
namespace SunDigitPeelingCompositionA639
open SunDigitPeelingA639

private theorem count_union_bound {α : Type u} (choices : List α) (f g : α → Bool) :
    choices.countP (fun x => f x || g x) ≤ choices.countP f + choices.countP g := by
  induction choices with
  | nil => simp
  | cons x choices ih =>
    simp only [List.countP_cons]
    cases f x <;> cases g x <;> simp <;> omega

private theorem count_partition {α : Type u} (choices : List α) (f : α → Bool) :
    choices.countP f + choices.countP (fun x => !(f x)) = choices.length := by
  induction choices with
  | nil => simp
  | cons x choices ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f x <;> simp <;> omega

/-- Different constraints may have different capacities. Their overlap can
only reduce the number of blocked positions. -/
theorem blocked_count_le_sum {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (cap : β → Nat) :
    (∀ row ∈ rows, choices.countP (bad row) ≤ cap row) →
    choices.countP (blocked rows bad) ≤ (rows.map cap).sum := by
  induction rows with
  | nil => intro _; simp [blocked]
  | cons row rows ih =>
    intro capacity
    have head_bound := capacity row List.mem_cons_self
    have tail_bound := ih (fun r hr => capacity r (List.mem_cons_of_mem _ hr))
    have union_bound := count_union_bound choices (bad row) (blocked rows bad)
    have identity : blocked (row :: rows) bad =
        (fun x => bad row x || blocked rows bad x) := rfl
    rw [identity]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A nonuniform capacity budget leaves at least this many surviving positions. -/
theorem surviving_length_lower_sum {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (cap : β → Nat)
    (capacity : ∀ row ∈ rows, choices.countP (bad row) ≤ cap row) :
    choices.length - (rows.map cap).sum ≤ (surviving choices rows bad).length := by
  have excluded := blocked_count_le_sum choices rows bad cap capacity
  have partition := count_partition choices (blocked rows bad)
  have kept : choices.countP (fun x => !(blocked rows bad x)) =
      (surviving choices rows bad).length := List.countP_eq_length_filter
  omega

/-- A strict total capacity deficit supplies an actual choice avoiding every
constraint, even when their individual capacities differ. -/
theorem survivor_exists_of_sum_lt {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (cap : β → Nat)
    (capacity : ∀ row ∈ rows, choices.countP (bad row) ≤ cap row)
    (budget : (rows.map cap).sum < choices.length) :
    ∃ x ∈ choices, ∀ row ∈ rows, bad row x = false := by
  have lower := surviving_length_lower_sum choices rows bad cap capacity
  have positive : 0 < (surviving choices rows bad).length := by omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos positive
  obtain ⟨in_choices, avoids⟩ := (mem_surviving choices rows bad x).mp hx
  exact ⟨x, in_choices, avoids⟩

/-- A stage may choose its constraint list and every exclusion using the entire
previous partial assignment. Digits are prepended to that assignment. -/
structure Stage where
  radix : Nat
  budget : Nat
  rows : List Nat → List Nat
  bad : List Nat → Nat → Nat → Bool

/-- Enumerate the surviving one-digit extensions as complete partial vectors. -/
noncomputable def advance (stage : Stage) (parents : List (List Nat)) : List (List Nat) :=
  (extensions parents (fun _ => List.range stage.radix) stage.rows stage.bad).map
    (fun pair => pair.2 :: pair.1)

/-- Every listed constraint has at most one forbidden digit, with the stated
uniform budget, on the partial assignments actually reached. -/
def ValidOn (stage : Stage) (parents : List (List Nat)) : Prop :=
  ∀ parent ∈ parents, (stage.rows parent).length ≤ stage.budget ∧
    ∀ row ∈ stage.rows parent, ∀ x < stage.radix, ∀ y < stage.radix,
      stage.bad parent row x = true → stage.bad parent row y = true → x = y

/-- A stage multiplies the count by its remaining-choice lower bound. -/
theorem advance_count (stage : Stage) (parents : List (List Nat))
    (valid : ValidOn stage parents) :
    parents.length * (stage.radix - stage.budget) ≤ (advance stage parents).length := by
  have lower := extensions_count parents (fun _ => List.range stage.radix)
    stage.rows stage.bad stage.radix stage.budget
    (fun _ _ => List.length_range)
    (fun parent hp => (valid parent hp).1)
    (fun parent hp row hr =>
      countP_le_one_of_unique (List.range stage.radix) (stage.bad parent row)
        List.nodup_range (fun x hx y hy tx ty =>
          (valid parent hp).2 row hr x (List.mem_range.mp hx)
            y (List.mem_range.mp hy) tx ty))
  simpa only [advance, List.length_map] using lower

private theorem pack_injective {x y : List Nat × Nat}
    (eq : x.2 :: x.1 = y.2 :: y.1) : x = y := by
  cases x with
  | mk xs a =>
    cases y with
    | mk ys b =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rfl

/-- Neither the filtering nor the encoding of the new digit introduces duplicates. -/
theorem advance_nodup (stage : Stage) (parents : List (List Nat))
    (distinct : parents.Nodup) : (advance stage parents).Nodup := by
  apply List.Pairwise.map (fun pair => pair.2 :: pair.1)
    (fun x y (different : x ≠ y) eq => different (pack_injective eq))
  exact extensions_nodup parents (fun _ => List.range stage.radix)
    stage.rows stage.bad distinct (fun _ _ => List.nodup_range)

/-- Each enumerated extension carries its parent and an actually valid digit. -/
theorem mem_advance (stage : Stage) (parents : List (List Nat)) (result : List Nat) :
    result ∈ advance stage parents ↔
      ∃ parent ∈ parents, ∃ digit < stage.radix,
        (∀ row ∈ stage.rows parent, stage.bad parent row digit = false) ∧
          result = digit :: parent := by
  constructor
  · intro member
    obtain ⟨pair, member_pair, encoded⟩ := List.mem_map.mp member
    obtain ⟨parent, hp, member_digit⟩ := List.mem_flatMap.mp member_pair
    obtain ⟨digit, hd, rfl⟩ := List.mem_map.mp member_digit
    obtain ⟨hrange, avoids⟩ :=
      (mem_surviving (List.range stage.radix) (stage.rows parent) (stage.bad parent) digit).mp hd
    exact ⟨parent, hp, digit, List.mem_range.mp hrange, avoids, encoded.symm⟩
  · rintro ⟨parent, hp, digit, hd, avoids, rfl⟩
    apply List.mem_map.mpr
    refine ⟨(parent, digit), ?_, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨parent, hp, ?_⟩
    apply List.mem_map.mpr
    refine ⟨digit, ?_, rfl⟩
    exact (mem_surviving (List.range stage.radix) (stage.rows parent) (stage.bad parent) digit).mpr
      ⟨List.mem_range.mpr hd, avoids⟩

/-- Run the stages in the stated reverse-peeling order. -/
noncomputable def complete : List Stage → List (List Nat) → List (List Nat)
  | [], parents => parents
  | stage :: stages, parents => complete stages (advance stage parents)

/-- The product of the remaining-choice lower bounds. -/
def factor : List Stage → Nat
  | [] => 1
  | stage :: stages => (stage.radix - stage.budget) * factor stages

/-- Only reached partial assignments need satisfy each stage's budget and
uniqueness hypotheses. -/
def ValidSchedule : List Stage → List (List Nat) → Prop
  | [], _ => True
  | stage :: stages, parents =>
      ValidOn stage parents ∧ ValidSchedule stages (advance stage parents)

/-- The multiplicative bound applies to the actual fully extended assignment list. -/
theorem complete_count (stages : List Stage) (parents : List (List Nat))
    (valid : ValidSchedule stages parents) :
    parents.length * factor stages ≤ (complete stages parents).length := by
  induction stages generalizing parents with
  | nil => simp [complete, factor]
  | cons stage stages ih =>
    obtain ⟨first_valid, rest_valid⟩ := valid
    have first_bound := advance_count stage parents first_valid
    calc
      parents.length * factor (stage :: stages) =
          (parents.length * (stage.radix - stage.budget)) * factor stages := by
            simp [factor, Nat.mul_assoc]
      _ ≤ (advance stage parents).length * factor stages :=
        Nat.mul_le_mul_right _ first_bound
      _ ≤ (complete (stage :: stages) parents).length :=
        ih (advance stage parents) rest_valid

/-- All completed assignments are distinct when the starting assignments are distinct. -/
theorem complete_nodup (stages : List Stage) (parents : List (List Nat))
    (distinct : parents.Nodup) : (complete stages parents).Nodup := by
  induction stages generalizing parents with
  | nil => exact distinct
  | cons stage stages ih => exact ih (advance stage parents) (advance_nodup stage parents distinct)

/-- A concrete digit-by-digit history, including every actual avoidance condition. -/
def Trace : List Stage → List Nat → List Nat → Prop
  | [], parent, result => result = parent
  | stage :: stages, parent, result =>
      ∃ digit < stage.radix,
        (∀ row ∈ stage.rows parent, stage.bad parent row digit = false) ∧
          Trace stages (digit :: parent) result

/-- Membership in the final list is equivalent to a valid history from a listed
initial assignment. Thus the lower bound counts genuinely admissible outputs. -/
theorem mem_complete (stages : List Stage) (parents : List (List Nat)) (result : List Nat) :
    result ∈ complete stages parents ↔
      ∃ parent ∈ parents, Trace stages parent result := by
  induction stages generalizing parents with
  | nil => simp [complete, Trace]
  | cons stage stages ih =>
    rw [complete, ih]
    constructor
    · rintro ⟨middle, hm, history⟩
      obtain ⟨parent, hp, digit, hd, avoids, rfl⟩ := (mem_advance stage parents middle).mp hm
      exact ⟨parent, hp, digit, hd, avoids, history⟩
    · rintro ⟨parent, hp, digit, hd, avoids, history⟩
      refine ⟨digit :: parent, ?_, history⟩
      exact (mem_advance stage parents (digit :: parent)).mpr
        ⟨parent, hp, digit, hd, avoids, rfl⟩

end SunDigitPeelingCompositionA639
