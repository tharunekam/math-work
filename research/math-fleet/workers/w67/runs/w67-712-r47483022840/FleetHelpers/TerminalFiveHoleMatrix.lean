prelude
import FleetHelpers.IntegerBoxCertificate

namespace FleetHelpers.TerminalFiveHoleMatrix
open WordSampling IntegerBoxCertificate

structure Row where
  index : Nat
  multiplier : Nat
  bound : Int

structure Column where
  index : Nat
  coefficients : List Int

def entry (r : Row) (c : Column) : Int := (c.coefficients[r.index]?).getD 0

def weight (r : Row) : Int := (r.multiplier : Int)

def charge (rows : List Row) (c : Column) : Int :=
  negativePart (total rows (fun r => weight r * entry r c))

/-- Each chunk proves its own numerical contribution by kernel reduction. -/
structure Block (rows : List Row) where
  columns : List Column
  lower : Int
  checked : total columns (charge rows) = lower

def allColumns {rows : List Row} : List (Block rows) → List Column
  | [] => []
  | b :: tail => b.columns ++ allColumns tail

theorem totalAppend {A : Type} (xs ys : List A) (f : A → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a tail ih =>
    simp only [List.cons_append, total, ih, Int.add_assoc]

theorem checkedLower (rows : List Row) (blocks : List (Block rows)) :
    total (allColumns blocks) (charge rows) = total blocks (fun b => b.lower) := by
  induction blocks with
  | nil => rfl
  | cons b tail ih =>
    change total (b.columns ++ allColumns tail) (charge rows) =
      b.lower + total tail (fun x => x.lower)
    rw [totalAppend, b.checked, ih]

theorem excludesAssignment (rows : List Row) (blocks : List (Block rows))
    (strict : total rows (fun r => weight r * r.bound) < total blocks (fun b => b.lower))
    (denominator : Int) (positive : 0 < denominator) (value : Nat → Int)
    (box : ∀ c, c ∈ allColumns blocks → 0 ≤ value c.index ∧ value c.index ≤ denominator)
    (bounds : ∀ r, r ∈ rows → total (allColumns blocks) (fun c => entry r c * value c.index) ≤
      denominator * r.bound) : False := by
  refine IntegerBoxCertificate.excludes rows (allColumns blocks) entry weight Row.bound
      ?_ ?_ denominator positive (fun c => value c.index) box bounds
  · change total rows (fun r => weight r * r.bound) <
      total (allColumns blocks) (charge rows)
    rw [checkedLower]
    exact strict
  · intro r _
    exact Int.natCast_nonneg _

#print axioms checkedLower
#print axioms excludesAssignment

end FleetHelpers.TerminalFiveHoleMatrix
