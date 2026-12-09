import Init

/-! Coefficients of the fourth midpoint obstruction at a diagonal cubic.
The active diagonal entries are one and the other entries are zero. -/

namespace QuarticBlocks

structure Column where
  direction : Nat
  symmetric : List Nat
  deriving DecidableEq

structure Row where
  output : Nat
  monomial : List Nat
  deriving DecidableEq

/-- The symmetric triple is sorted. Every label in the support occurs. -/
def columns (size : Nat) : List Column :=
  let labels := List.range size
  labels.flatMap fun a => labels.flatMap fun b =>
    labels.flatMap fun c => labels.filterMap fun t =>
      if b ≤ c && c ≤ t && labels.all ([a, b, c, t].contains ·) then
        some ⟨a, [b, c, t]⟩
      else none

private def insertLabel (label : Nat) : List Nat → List Nat
  | [] => [label]
  | x :: xs => if label ≤ x then label :: x :: xs else x :: insertLabel label xs

private def ordered (labels : List Nat) : List Nat := labels.foldr insertLabel []

/-- Expand the three terms with coefficients 2, 5, and -4 in one output
coordinate. The two summed coordinates enumerate the ordered inputs of J. -/
def coefficient (size active : Nat) (row : Row) (col : Column) : Int := Id.run do
  let a := col.direction
  let r := row.output
  let mut total : Int := 0
  for b in List.range size do
    for c in List.range size do
      if (ordered [b, c, r]) == col.symmetric then
        if r < active && (ordered [a, b, c, r]) == row.monomial then total := total + 2
        if a < active && (ordered [a, a, b, c]) == row.monomial then total := total + 5
        if c < active && (ordered [a, b, c, c]) == row.monomial then total := total - 4
  return total

structure Certificate where
  size : Nat
  active : Nat
  selected : List Row
  scale : Nat
  leftInverse : List (List Int)

/-- Check the dimensions and the entire matrix identity L M = scale I. -/
def verifies (w : Certificate) : Bool := Id.run do
  let cols := columns w.size
  let n := cols.length
  let indices := List.range n
  if w.scale == 0 || w.active == 0 || w.size < w.active then return false
  if w.selected.length != n || w.leftInverse.length != n then return false
  if !(w.leftInverse.all (·.length == n)) then return false
  if !(w.selected.all (fun row =>
      row.output < w.size && row.monomial.length == 4 &&
      row.monomial.all (· < w.size) && row.monomial == (ordered row.monomial))) then return false
  let matrix := w.selected.map (fun row => cols.map (coefficient w.size w.active row))
  return indices.all fun i => indices.all fun j =>
    let total := (indices.map fun k =>
      w.leftInverse[i]![k]! * matrix[k]![j]!).sum
    total == (if i == j then (w.scale : Int) else 0)

end QuarticBlocks
