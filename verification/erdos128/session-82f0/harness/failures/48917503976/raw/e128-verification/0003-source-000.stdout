import Mathlib

/- Session sess-20261211-2255-82f0. Alternative pure data computation using
shrinking list matrices. Its output remains subject to the ordinary closed
CheckLeaf proposition; this module proves no real-weight conclusion.
Uncompiled draft for a source-bound arithmetic performance comparison. -/

set_option autoImplicit false

namespace E128Session82f0.Compact.ListArithmetic

abbrev Matrix := List (List ℤ)

def firstPivot : Matrix → Option (List ℤ × Matrix)
  | [] => none
  | row :: rows =>
      if row.headD 0 ≠ 0 then some (row, rows)
      else
        match firstPivot rows with
        | none => none
        | some (pivot, rest) => some (pivot, row :: rest)

def shrink (previous : ℤ) (pivot : List ℤ) (rows : Matrix) : Matrix :=
  let diagonal := pivot.headD 0
  rows.map fun row =>
    let left := row.headD 0
    List.zipWith (fun value top => (diagonal * value - left * top) / previous)
      row.tail pivot.tail

def triangularize : ℕ → ℤ → Matrix → Option Matrix
  | 0, _, _ => some []
  | count + 1, previous, rows =>
      match firstPivot rows with
      | none => none
      | some (pivot, rest) =>
          match triangularize count (pivot.headD 0) (shrink previous pivot rest) with
          | none => none
          | some lower => some (pivot :: lower)

def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def recover (den : ℤ) : Matrix → Option (List ℤ)
  | [] => some []
  | row :: rows =>
      match recover den rows with
      | none => none
      | some tail =>
          let diagonal := row.headD 0
          let right := den * (row.getLast?.getD 0) - dot row.tail tail
          if diagonal = 0 ∨ right % diagonal ≠ 0 then none
          else
            let value := right / diagonal
            if value < 0 then none else some (value :: tail)

def solve (count : ℕ) (input : Matrix) : Option (ℕ × List ℕ) :=
  if count = 0 then none
  else
    match triangularize count 1 input with
    | none => none
    | some upper =>
        let den := ((upper.getLast?.getD []).headD 0).natAbs
        if den = 0 then none
        else
          match recover (den : ℤ) upper with
          | none => none
          | some values =>
              let common := values.foldl (fun d value => Nat.gcd d value.natAbs) den
              if common = 0 then none
              else some (den / common, values.map fun value => value.toNat / common)

end E128Session82f0.Compact.ListArithmetic
