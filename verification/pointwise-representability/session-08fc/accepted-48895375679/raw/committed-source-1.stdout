module
prelude
public import Init.Data.List.Count
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Nat.Sum
import Init.Data.Nat.Lemmas
import Init.Omega

/-!
# Counting the extensions of a partially assigned digit vector

An arbitrary constraint may exclude at most one value on each digit fiber.
The constraints may overlap and their excluded values may depend on every
previously assigned digit.  Removing `k` such constraints from `q` choices
leaves at least `q-k` choices.  The tagged-fiber construction below preserves
distinctness and multiplies this lower bound by the number of distinct prefixes.

This is the generic finite counting step for the reverse digit-peeling argument
in the existing Sun four-square research.  It does not assert the prime-order
certificate, a CRT reconstruction, or the registered conjecture.

Session: sess-20261210-0037-a639.
-/

public section
namespace SunDigitPeelingA639

/-- A value is blocked if one of the listed constraints excludes it. -/
@[expose]
def blocked {α : Type u} {β : Type v} (rows : List β)
    (bad : β → α → Bool) (x : α) : Bool :=
  rows.any (fun row => bad row x)

/-- The surviving values, in their original order. -/
@[expose]
def surviving {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) : List α :=
  choices.filter (fun x => !(blocked rows bad x))

/-- Membership records every constraint, including repeated constraint positions. -/
theorem mem_surviving {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (x : α) :
    x ∈ surviving choices rows bad ↔
      x ∈ choices ∧ ∀ row ∈ rows, bad row x = false := by
  simp [surviving, blocked]

private theorem count_or_le {α : Type u} (choices : List α) (f g : α → Bool) :
    choices.countP (fun x => f x || g x) ≤ choices.countP f + choices.countP g := by
  induction choices with
  | nil => simp
  | cons x choices ih =>
    simp only [List.countP_cons]
    cases f x <;> cases g x <;> simp <;> omega

private theorem count_complement {α : Type u} (choices : List α) (f : α → Bool) :
    choices.countP f + choices.countP (fun x => !(f x)) = choices.length := by
  induction choices with
  | nil => simp
  | cons x choices ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f x <;> simp <;> omega

/-- A Boolean constraint with at most one accepted value has capacity at most one
on a duplicate-free list. -/
theorem countP_le_one_of_unique {α : Type u} (choices : List α) (test : α → Bool) :
    choices.Nodup →
    (∀ x ∈ choices, ∀ y ∈ choices, test x = true → test y = true → x = y) →
    choices.countP test ≤ 1 := by
  induction choices with
  | nil => intro _ _; simp
  | cons a choices ih =>
    intro distinct unique
    obtain ⟨not_mem, distinct_tail⟩ := List.nodup_cons.mp distinct
    have tail_bound := ih distinct_tail (fun x hx y hy tx ty =>
      unique x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) tx ty)
    cases ha : test a with
    | false => simpa [List.countP_cons, ha] using tail_bound
    | true =>
      have tail_zero : choices.countP test = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx tx
        have eq : x = a := unique x (List.mem_cons_of_mem _ hx)
          a List.mem_cons_self tx ha
        exact not_mem (eq ▸ hx)
      simp [ha, tail_zero]

/-- The union of the excluded values has size at most the number of constraints.
No independence or disjointness of the exclusions is required. -/
theorem blocked_count_le {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) :
    (∀ row ∈ rows, choices.countP (bad row) ≤ 1) →
    choices.countP (blocked rows bad) ≤ rows.length := by
  induction rows with
  | nil => intro _; simp [blocked]
  | cons row rows ih =>
    intro capacity
    have head_bound := capacity row List.mem_cons_self
    have tail_bound := ih (fun r hr => capacity r (List.mem_cons_of_mem _ hr))
    have union_bound := count_or_le choices (bad row) (blocked rows bad)
    have identity : blocked (row :: rows) bad =
        (fun x => bad row x || blocked rows bad x) := rfl
    rw [identity]
    simp only [List.length_cons]
    omega

/-- At least `length choices - length rows` digit values survive.  The result
counts positions when the input list has duplicates. -/
theorem surviving_length_lower {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool)
    (capacity : ∀ row ∈ rows, choices.countP (bad row) ≤ 1) :
    choices.length - rows.length ≤ (surviving choices rows bad).length := by
  have excluded := blocked_count_le choices rows bad capacity
  have partition := count_complement choices (blocked rows bad)
  have kept : choices.countP (fun x => !(blocked rows bad x)) =
      (surviving choices rows bad).length := List.countP_eq_length_filter
  omega

/-- Filtering a duplicate-free digit domain retains distinct values. -/
theorem surviving_nodup {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (distinct : choices.Nodup) :
    (surviving choices rows bad).Nodup := by
  exact List.Pairwise.filter (fun x => !(blocked rows bad x)) distinct

/-- The actual `q`-element digit domain satisfies the lower bound under the
semantic hypothesis that each constraint excludes at most one digit. -/
theorem digit_survivors_bound {β : Type u} (q : Nat) (rows : List β)
    (bad : β → Nat → Bool)
    (unique : ∀ row ∈ rows, ∀ x < q, ∀ y < q,
      bad row x = true → bad row y = true → x = y) :
    q - rows.length ≤ (surviving (List.range q) rows bad).length := by
  have bound := surviving_length_lower (List.range q) rows bad (fun row hr =>
    countP_le_one_of_unique (List.range q) (bad row) List.nodup_range
      (fun x hx y hy tx ty => unique row hr x (List.mem_range.mp hx)
        y (List.mem_range.mp hy) tx ty))
  simpa only [List.length_range] using bound

/-- A strict deletion budget gives an actual digit satisfying every constraint. -/
theorem digit_survivor_exists {β : Type u} (q : Nat) (rows : List β)
    (bad : β → Nat → Bool)
    (budget : rows.length < q)
    (unique : ∀ row ∈ rows, ∀ x < q, ∀ y < q,
      bad row x = true → bad row y = true → x = y) :
    ∃ x < q, ∀ row ∈ rows, bad row x = false := by
  have lower := digit_survivors_bound q rows bad unique
  have positive : 0 < (surviving (List.range q) rows bad).length := by omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos positive
  obtain ⟨in_range, avoids⟩ := (mem_surviving (List.range q) rows bad x).mp hx
  exact ⟨x, List.mem_range.mp in_range, avoids⟩

/-- Tag every surviving digit with its previously assigned parent. -/
@[expose]
noncomputable def extensions {α : Type u} {β : Type v} {γ : Type w} (prefixes : List γ)
    (choices : γ → List α) (rows : γ → List β)
    (bad : γ → β → α → Bool) : List (γ × α) :=
  prefixes.flatMap (fun parent =>
    (surviving (choices parent) (rows parent) (bad parent)).map
      (fun digit => (parent, digit)))

/-- A uniform `q-k` extension guarantee multiplies by the number of prefixes.
Both the constraints and their forbidden values may depend on the parent. -/
theorem extensions_count {α : Type u} {β : Type v} {γ : Type w}
    (prefixes : List γ) (choices : γ → List α) (rows : γ → List β)
    (bad : γ → β → α → Bool) (q k : Nat) :
    (∀ parent ∈ prefixes, (choices parent).length = q) →
    (∀ parent ∈ prefixes, (rows parent).length ≤ k) →
    (∀ parent ∈ prefixes, ∀ row ∈ rows parent,
      (choices parent).countP (bad parent row) ≤ 1) →
    prefixes.length * (q-k) ≤ (extensions prefixes choices rows bad).length := by
  induction prefixes with
  | nil => intro _ _ _; simp [extensions]
  | cons parent prefixes ih =>
    intro sizes budgets capacities
    have size := sizes parent List.mem_cons_self
    have budget := budgets parent List.mem_cons_self
    have local_lower := surviving_length_lower (choices parent) (rows parent)
      (bad parent) (capacities parent List.mem_cons_self)
    have lower : q-k ≤ (surviving (choices parent) (rows parent) (bad parent)).length := by
      omega
    have rest := ih
      (fun p hp => sizes p (List.mem_cons_of_mem _ hp))
      (fun p hp => budgets p (List.mem_cons_of_mem _ hp))
      (fun p hp => capacities p (List.mem_cons_of_mem _ hp))
    change (prefixes.length + 1) * (q-k) ≤
      ((surviving (choices parent) (rows parent) (bad parent)).map
        (fun digit => (parent, digit)) ++ extensions prefixes choices rows bad).length
    rw [List.length_append, List.length_map, Nat.add_mul, Nat.one_mul]
    omega

/-- If prefixes and each digit domain are duplicate-free, the counted extensions
are distinct tagged assignments, rather than repeated positions. -/
theorem extensions_nodup {α : Type u} {β : Type v} {γ : Type w}
    (prefixes : List γ) (choices : γ → List α) (rows : γ → List β)
    (bad : γ → β → α → Bool) (prefix_distinct : prefixes.Nodup)
    (digit_distinct : ∀ parent ∈ prefixes, (choices parent).Nodup) :
    (extensions prefixes choices rows bad).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro parent hp
    apply List.Pairwise.map (fun digit => (parent, digit))
      (fun x y (different : x ≠ y) eq => different (congrArg Prod.snd eq))
    exact surviving_nodup (choices parent) (rows parent) (bad parent) (digit_distinct parent hp)
  · apply List.Pairwise.imp ?_ prefix_distinct
    intro p q different x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact different (congrArg Prod.fst eq)

end SunDigitPeelingA639
