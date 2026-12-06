module
prelude
public import Init.Data.Nat.Lemmas
public import Init.RCases

@[expose] public section
namespace FibonacciShiftCover

def histogramMass {α : Type u} (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => weight x + histogramMass weight xs

def selectedClasses {α : Type u} (select : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => if select x then (selectedClasses select xs).succ else selectedClasses select xs

/-- Above-threshold classes consume at least `unit` units of histogram mass each. -/
theorem marked_count_mul_le_sum {α : Type u} (select : α → Bool)
    (weight : α → Nat) (unit : Nat) (xs : List α)
    (h : ∀ x, select x = true → unit ≤ weight x) :
    selectedClasses select xs * unit ≤ histogramMass weight xs := by
  induction xs with
  | nil => simp [selectedClasses, histogramMass]
  | cons a xs ih =>
    cases ha : select a with
    | false =>
      simpa [selectedClasses, histogramMass, ha] using
        (Nat.add_le_add (Nat.zero_le (weight a)) ih)
    | true =>
      simpa [selectedClasses, histogramMass, ha, Nat.succ_mul, Nat.add_comm] using
        (Nat.add_le_add (h a ha) ih)

/-- Use integer cross multiplication for a rational threshold. -/
theorem marked_weighted_bound {α : Type u} (select : α → Bool)
    (occurrences : α → Nat) (unit scale : Nat) (xs : List α)
    (h : ∀ x, select x = true → unit ≤ occurrences x * scale) :
    selectedClasses select xs * unit ≤ histogramMass (fun x => occurrences x * scale) xs :=
  marked_count_mul_le_sum select (fun x => occurrences x * scale) unit xs h

/-- On rows outside a horizontal strip, covering a product forces all its
    columns outside the vertical strip into the remaining incidence relation. -/
theorem stripe_intersection {α : Type u} {β : Type v}
    {rows horizontal : α → Prop} {cols vertical : β → Prop} {inc : α → β → Prop}
    (cover : ∀ x, rows x → ∀ y, cols y → horizontal x ∨ vertical y ∨ inc x y)
    {y : β} (hy : cols y) (hoff : ¬vertical y) :
    ∀ x, rows x → ¬horizontal x → inc x y := by
  intro x hx hout
  rcases cover x hx y hy with inside | inside | cell
  · exact False.elim (hout inside)
  · exact False.elim (hoff inside)
  · exact cell

/-- A single missing incidence in every possible nonempty surviving product
    rules out the two strips plus a third characteristic. -/
theorem uncovered_of_missing_intersection {α : Type u} {β : Type v}
    {rows horizontal : α → Prop} {cols vertical : β → Prop} {inc : α → β → Prop}
    (gap : ∃ y, cols y ∧ ¬vertical y ∧ ∃ x, rows x ∧ ¬horizontal x ∧ ¬inc x y) :
    ¬(∀ x, rows x → ∀ y, cols y → horizontal x ∨ vertical y ∨ inc x y) := by
  intro cover
  rcases gap with ⟨y, hy, hoff, x, hx, hout, hcell⟩
  exact hcell (stripe_intersection cover hy hoff x hx hout)

end FibonacciShiftCover

#print axioms FibonacciShiftCover.marked_count_mul_le_sum
#print axioms FibonacciShiftCover.marked_weighted_bound
#print axioms FibonacciShiftCover.uncovered_of_missing_intersection
