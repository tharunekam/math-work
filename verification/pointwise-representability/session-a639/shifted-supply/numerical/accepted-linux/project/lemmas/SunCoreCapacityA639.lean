module
prelude
public import lemmas.SunDigitPeelingCompositionA639
public import Init.Data.List.Nat.Prod
import Init.Data.Nat.Lemmas
import Init.Data.Nat.MinMax
import Init.ByCases
import Init.Omega

/-!
# Conditional Cartesian capacity bounds

Each coordinate domain may already have been restricted by arbitrary pure
constraints. Only its actual finite list, a positive lower bound for its size,
and the capacity of each remaining coordinate test are assumed. A mixed
constraint is a rectangle: it holds exactly when all its coordinate tests hold.

The normalized union bound below supplies an actual vector outside every listed
rectangle. Different constraints may overlap arbitrarily. No independence
between constraints, prime-order semantics, CRT reconstruction, or assertion of
the registered Sun conjecture is assumed or proved here.

Lists count positions; `grid_nodup` records when these are distinct assignments.
Session: sess-20261210-0037-a639.
-/

public section
namespace SunCoreCapacityA639
open SunDigitPeelingA639 SunDigitPeelingCompositionA639

/-- Replace an unknown positive coordinate size by a known lower bound without
underestimating the excluded fraction. The integer form also holds at zero. -/
theorem coordinate_ratio (L A B cap : Nat)
    (lower : L ≤ A) (bounded : B ≤ A) (capacity : B ≤ cap) :
    L * B ≤ min L cap * A := by
  by_cases h : L ≤ cap
  · simpa only [Nat.min_eq_left h] using Nat.mul_le_mul_left L bounded
  · have hc : cap ≤ L := by omega
    simpa only [Nat.min_eq_right hc, Nat.mul_comm] using
      Nat.mul_le_mul lower capacity

/-- Pointwise inequalities multiply across a finite list of coordinates. -/
theorem product_mono {ι : Type u} (indices : List ι) (f g : ι → Nat)
    (bounds : ∀ i ∈ indices, f i ≤ g i) :
    (indices.map f).prod ≤ (indices.map g).prod := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (bounds i List.mem_cons_self)
      (ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)))

/-- Positive coordinate sizes give a positive product, including the empty grid. -/
theorem product_positive {ι : Type u} (indices : List ι) (f : ι → Nat)
    (positive : ∀ i ∈ indices, 0 < f i) :
    0 < (indices.map f).prod := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (positive i List.mem_cons_self)
      (ih (fun j hj => positive j (List.mem_cons_of_mem _ hj)))

/-- A rectangle's relative capacity is bounded using coordinate lower bounds.
All products retain the order and multiplicity of the coordinate list. -/
theorem product_ratio {ι : Type u} (indices : List ι)
    (lower size hits cap : ι → Nat)
    (lower_bounds : ∀ i ∈ indices, lower i ≤ size i)
    (size_bounds : ∀ i ∈ indices, hits i ≤ size i)
    (capacities : ∀ i ∈ indices, hits i ≤ cap i) :
    (indices.map lower).prod * (indices.map hits).prod ≤
      (indices.map (fun i => min (lower i) (cap i))).prod *
        (indices.map size).prod := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    have head := coordinate_ratio (lower i) (size i) (hits i) (cap i)
      (lower_bounds i List.mem_cons_self) (size_bounds i List.mem_cons_self)
      (capacities i List.mem_cons_self)
    have tail := ih
      (fun j hj => lower_bounds j (List.mem_cons_of_mem _ hj))
      (fun j hj => size_bounds j (List.mem_cons_of_mem _ hj))
      (fun j hj => capacities j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul head tail

/-- Enumerate the Cartesian product in the supplied coordinate order. -/
noncomputable def grid {ι : Type u} {α : Type v} (choices : ι → List α) : List ι → List (List α)
  | [] => [[]]
  | i :: indices => (choices i).flatMap (fun x =>
      (grid choices indices).map (fun tail => x :: tail))

/-- A rectangular exclusion accepts exactly the vectors whose coordinates all
pass its tests. Vectors of the wrong length are rejected. -/
def rectangle {ι : Type u} {α : Type v} (test : ι → α → Bool) :
    List ι → List α → Bool
  | [], [] => true
  | i :: indices, x :: tail => test i x && rectangle test indices tail
  | _, _ => false

private theorem sum_constant {α : Type u} (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

private theorem sum_indicator {α : Type u} (xs : List α) (p : α → Bool) (n : Nat) :
    (xs.map (fun x => if p x then n else 0)).sum = xs.countP p * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_mul, Nat.add_comm]

/-- The actual Cartesian enumeration has the product of the domain sizes. -/
theorem grid_length {ι : Type u} {α : Type v} (choices : ι → List α)
    (indices : List ι) :
    (grid choices indices).length = (indices.map (fun i => (choices i).length)).prod := by
  induction indices with
  | nil => simp [grid]
  | cons i indices ih =>
    simp only [grid, List.length_flatMap, List.length_map,
      List.map_cons, List.prod_cons]
    rw [sum_constant, ih]

/-- Every enumerated vector has exactly one entry per coordinate position. -/
theorem grid_vector_length {ι : Type u} {α : Type v} (choices : ι → List α)
    (indices : List ι) (xs : List α) :
    xs ∈ grid choices indices → xs.length = indices.length := by
  induction indices generalizing xs with
  | nil => simp [grid]
  | cons i indices ih =>
    intro hx
    obtain ⟨x, _, tail_mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp tail_mem
    simp only [List.length_cons, ih tail ht]

/-- Duplicate-free coordinate domains give distinct complete assignments. -/
theorem grid_nodup {ι : Type u} {α : Type v} (choices : ι → List α)
    (indices : List ι) (distinct : ∀ i ∈ indices, (choices i).Nodup) :
    (grid choices indices).Nodup := by
  induction indices with
  | nil => simp [grid]
  | cons i indices ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.Pairwise.map (fun tail => x :: tail)
        (fun a b (different : a ≠ b) eq => different (List.cons.inj eq).2)
      exact ih (fun j hj => distinct j (List.mem_cons_of_mem _ hj))
    · apply List.Pairwise.imp ?_ (distinct i List.mem_cons_self)
      intro x y different a ha b hb eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact different (List.cons.inj eq).1

private theorem count_cons_rectangle {ι : Type u} {α : Type v}
    (test : ι → α → Bool) (i : ι) (indices : List ι)
    (x : α) (tails : List (List α)) :
    (tails.map (fun tail => x :: tail)).countP (rectangle test (i :: indices)) =
      if test i x then tails.countP (rectangle test indices) else 0 := by
  rw [List.countP_map]
  cases h : test i x <;> simp [Function.comp_def, rectangle, h]

/-- Rectangular exclusion counts factor over the actual finite coordinate
domains. No assumptions about other rectangles enter this identity. -/
theorem rectangle_count {ι : Type u} {α : Type v} (choices : ι → List α)
    (indices : List ι) (test : ι → α → Bool) :
    (grid choices indices).countP (rectangle test indices) =
      (indices.map (fun i => (choices i).countP (test i))).prod := by
  induction indices with
  | nil => simp [grid, rectangle]
  | cons i indices ih =>
    simp only [grid, List.countP_flatMap, Function.comp_def,
      count_cons_rectangle, List.map_cons, List.prod_cons]
    rw [sum_indicator, ih]

/-- The numerator of the normalized capacity for one rectangle. -/
def normalizedWeight {ι : Type u} (indices : List ι) (lower cap : ι → Nat) : Nat :=
  (indices.map (fun i => min (lower i) (cap i))).prod

/-- Each actual rectangle satisfies the normalized capacity inequality. -/
theorem rectangle_ratio {ι : Type u} {α : Type v} (choices : ι → List α)
    (indices : List ι) (test : ι → α → Bool) (lower cap : ι → Nat)
    (lower_bounds : ∀ i ∈ indices, lower i ≤ (choices i).length)
    (capacities : ∀ i ∈ indices, (choices i).countP (test i) ≤ cap i) :
    (indices.map lower).prod *
        (grid choices indices).countP (rectangle test indices) ≤
      normalizedWeight indices lower cap * (grid choices indices).length := by
  rw [rectangle_count, grid_length]
  exact product_ratio indices lower (fun i => (choices i).length)
    (fun i => (choices i).countP (test i)) cap lower_bounds
    (fun _ _ => List.countP_le_length) capacities

/-- Add individually scaled capacities while retaining repeated constraints. -/
theorem scaled_sum_bound {β : Type u} (rows : List β) (hits weight : β → Nat)
    (denominator total : Nat)
    (capacities : ∀ row ∈ rows, denominator * hits row ≤ weight row * total) :
    denominator * (rows.map hits).sum ≤ (rows.map weight).sum * total := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add (capacities row List.mem_cons_self)
      (ih (fun r hr => capacities r (List.mem_cons_of_mem _ hr)))

/-- A strict normalized union budget produces a genuinely surviving value in
an arbitrary finite domain. Excluded sets need not be independent or disjoint. -/
theorem normalized_survivor_exists {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (weight : β → Nat) (denominator : Nat)
    (nonempty : 0 < choices.length)
    (capacities : ∀ row ∈ rows,
      denominator * choices.countP (bad row) ≤ weight row * choices.length)
    (budget : (rows.map weight).sum < denominator) :
    ∃ x ∈ choices, ∀ row ∈ rows, bad row x = false := by
  have bound := scaled_sum_bound rows (fun row => choices.countP (bad row))
    weight denominator choices.length capacities
  have strict := Nat.mul_lt_mul_of_pos_right budget nonempty
  have count_budget : (rows.map (fun row => choices.countP (bad row))).sum <
      choices.length := by
    apply Nat.lt_of_not_ge
    intro opposite
    have enlarged := Nat.mul_le_mul_left denominator opposite
    have impossible := Nat.lt_of_le_of_lt (Nat.le_trans enlarged bound) strict
    exact (Nat.lt_irrefl _) impossible
  exact survivor_exists_of_sum_lt choices rows bad (fun row => choices.countP (bad row))
    (fun _ _ => Nat.le_refl _) count_budget

/-- If the denominator is itself a lower bound for the domain size, its
normalized budget deficit is a lower bound for the actual survivor count. -/
theorem normalized_survivor_count {α : Type u} {β : Type v} (choices : List α)
    (rows : List β) (bad : β → α → Bool) (weight : β → Nat) (denominator : Nat)
    (positive : 0 < denominator) (size_lower : denominator ≤ choices.length)
    (capacities : ∀ row ∈ rows,
      denominator * choices.countP (bad row) ≤ weight row * choices.length)
    (budget : (rows.map weight).sum ≤ denominator) :
    denominator - (rows.map weight).sum ≤ (surviving choices rows bad).length := by
  let hits := (rows.map (fun row => choices.countP (bad row))).sum
  let weightSum := (rows.map weight).sum
  let slack := denominator - weightSum
  have bound : denominator * hits ≤ weightSum * choices.length :=
    scaled_sum_bound rows (fun row => choices.countP (bad row))
      weight denominator choices.length capacities
  have restored : weightSum + slack = denominator := by
    dsimp [weightSum, slack]
    omega
  have slack_bound : denominator * slack ≤ slack * choices.length := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right slack size_lower
  have combined : denominator * (hits + slack) ≤ denominator * choices.length := by
    calc
      denominator * (hits + slack) = denominator * hits + denominator * slack :=
        Nat.mul_add _ _ _
      _ ≤ weightSum * choices.length + slack * choices.length :=
        Nat.add_le_add bound slack_bound
      _ = (weightSum + slack) * choices.length := (Nat.add_mul _ _ _).symm
      _ = denominator * choices.length := by rw [restored]
  have sum_bound : hits + slack ≤ choices.length :=
    Nat.le_of_mul_le_mul_left combined positive
  have kept := surviving_length_lower_sum choices rows bad
    (fun row => choices.countP (bad row)) (fun _ _ => Nat.le_refl _)
  change choices.length - hits ≤ (surviving choices rows bad).length at kept
  change slack ≤ (surviving choices rows bad).length
  omega

/-- The product lower bound minus the total normalized weight bounds the
number of actual complete vectors avoiding all the rectangles. -/
theorem cartesian_survivor_count {ι : Type u} {α : Type v} {β : Type w}
    (choices : ι → List α) (indices : List ι) (rows : List β)
    (test : β → ι → α → Bool) (lower : ι → Nat) (cap : β → ι → Nat)
    (positive : ∀ i ∈ indices, 0 < lower i)
    (lower_bounds : ∀ i ∈ indices, lower i ≤ (choices i).length)
    (capacities : ∀ row ∈ rows, ∀ i ∈ indices,
      (choices i).countP (test row i) ≤ cap row i)
    (budget : (rows.map (fun row => normalizedWeight indices lower (cap row))).sum ≤
      (indices.map lower).prod) :
    (indices.map lower).prod -
        (rows.map (fun row => normalizedWeight indices lower (cap row))).sum ≤
      (surviving (grid choices indices) rows
        (fun row => rectangle (test row) indices)).length := by
  have grid_lower : (indices.map lower).prod ≤ (grid choices indices).length := by
    rw [grid_length]
    exact product_mono indices lower (fun i => (choices i).length) lower_bounds
  apply normalized_survivor_count (grid choices indices) rows
    (fun row => rectangle (test row) indices)
    (fun row => normalizedWeight indices lower (cap row))
    (indices.map lower).prod (product_positive indices lower positive) grid_lower ?_ budget
  intro row hr
  exact rectangle_ratio choices indices (test row) lower (cap row)
    lower_bounds (capacities row hr)

/-- An actual Cartesian vector survives all rectangular exclusions whenever
their summed normalized weights are strictly below the product lower bound.
The only semantic assumptions are the displayed coordinate size/capacity
bounds. In particular no independence between different rows is assumed. -/
theorem cartesian_survivor_exists {ι : Type u} {α : Type v} {β : Type w}
    (choices : ι → List α) (indices : List ι) (rows : List β)
    (test : β → ι → α → Bool) (lower : ι → Nat) (cap : β → ι → Nat)
    (positive : ∀ i ∈ indices, 0 < lower i)
    (lower_bounds : ∀ i ∈ indices, lower i ≤ (choices i).length)
    (capacities : ∀ row ∈ rows, ∀ i ∈ indices,
      (choices i).countP (test row i) ≤ cap row i)
    (budget : (rows.map (fun row => normalizedWeight indices lower (cap row))).sum <
      (indices.map lower).prod) :
    ∃ xs ∈ grid choices indices,
      ∀ row ∈ rows, rectangle (test row) indices xs = false := by
  have grid_positive : 0 < (grid choices indices).length := by
    rw [grid_length]
    apply product_positive
    intro i hi
    exact Nat.lt_of_lt_of_le (positive i hi) (lower_bounds i hi)
  apply normalized_survivor_exists (grid choices indices) rows
    (fun row => rectangle (test row) indices)
    (fun row => normalizedWeight indices lower (cap row))
    (indices.map lower).prod grid_positive ?_ budget
  intro row hr
  exact rectangle_ratio choices indices (test row) lower (cap row)
    lower_bounds (capacities row hr)

end SunCoreCapacityA639
