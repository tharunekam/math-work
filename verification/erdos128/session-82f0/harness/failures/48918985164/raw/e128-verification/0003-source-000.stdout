import Mathlib

/- Session sess-20261211-2255-82f0. Candidate pure data reconstruction.
Balanced-base polynomial encodings perform one integer update per matrix
row. Conservative magnitude bounds widen the digit base before an update.
The result must still pass CheckLeaf; this module proves no real inequality.
Uncompiled draft for a distinct source-bound arithmetic probe. -/

set_option autoImplicit false

namespace E128Session82f0.Compact.PackedArithmetic

structure BoundedRow where
  value : ℤ
  bound : ℕ

structure StoredRow where
  base : ℤ
  value : ℤ

def head (base value : ℤ) : ℤ := (value + base / 2) % base - base / 2

def tail (base value : ℤ) : ℤ := (value - head base value) / base

def pack (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | value :: rest => value + base * pack base rest

def rebase : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _ => 0
  | count + 1, old, new, value =>
      head old value + new * rebase count old new (tail old value)

def fitBase : ℕ → ℕ → ℤ → ℤ
  | 0, _, base => base
  | fuel + 1, bound, base =>
      if 2 * (bound : ℤ) < base then base
      else fitBase fuel bound (base * base)

def firstPivot (base : ℤ) : List BoundedRow → Option (BoundedRow × List BoundedRow)
  | [] => none
  | row :: rows =>
      if head base row.value ≠ 0 then some (row, rows)
      else
        match firstPivot base rows with
        | none => none
        | some (pivot, rest) => some (pivot, row :: rest)

def eliminate : ℕ → ℤ → ℤ → List BoundedRow → Option (List StoredRow)
  | 0, _, _, _ => some []
  | count + 1, base, previous, rows =>
      match firstPivot base rows with
      | none => none
      | some (pivot, rest) =>
          let diagonal := head base pivot.value
          let prepared := rest.map fun row =>
            (row.value, (diagonal.natAbs * row.bound +
              (head base row.value).natAbs * pivot.bound) / previous.natAbs)
          let largest := prepared.foldl (fun bound row => max bound row.2) 0
          let newBase := fitBase 10 largest base
          let pivotValue := if base = newBase then pivot.value
            else rebase (count + 2) base newBase pivot.value
          let lower := prepared.map fun row =>
            let left := head base row.1
            let value := if base = newBase then row.1
              else rebase (count + 2) base newBase row.1
            ({ value := ((diagonal * value - left * pivotValue) / previous) / newBase
               bound := row.2 } : BoundedRow)
          match eliminate count newBase diagonal lower with
          | none => none
          | some result => some ({ base := base, value := pivot.value } :: result)

def dotAndRight (base : ℤ) : ℤ → List ℤ → ℤ × ℤ
  | row, [] => (0, head base row)
  | row, value :: values =>
      let rest := dotAndRight base (tail base row) values
      (head base row * value + rest.1, rest.2)

def recover (den : ℤ) : List StoredRow → Option (List ℤ)
  | [] => some []
  | row :: rows =>
      match recover den rows with
      | none => none
      | some values =>
          let diagonal := head row.base row.value
          let parts := dotAndRight row.base (tail row.base row.value) values
          let right := den * parts.2 - parts.1
          if diagonal = 0 ∨ right % diagonal ≠ 0 then none
          else
            let value := right / diagonal
            if value < 0 then none else some (value :: values)

def solve (count : ℕ) (input : List (List ℤ)) : Option (ℕ × List ℕ) :=
  if count = 0 then none
  else
    let base : ℤ := 4294967296
    let rows := input.map fun row =>
      ({ value := pack base row
         bound := row.foldl (fun bound value => max bound value.natAbs) 0 } : BoundedRow)
    let largest := rows.foldl (fun bound row => max bound row.bound) 0
    if base ≤ 2 * (largest : ℤ) then none
    else
      match eliminate count base 1 rows with
      | none => none
      | some upper =>
          let last := upper.getLast?.getD { base := 2, value := 0 }
          let den := (head last.base last.value).natAbs
          if den = 0 then none
          else
            match recover (den : ℤ) upper with
            | none => none
            | some values =>
                let common := values.foldl (fun d value => Nat.gcd d value.natAbs) den
                if common = 0 then none
                else some (den / common, values.map fun value => value.toNat / common)

end E128Session82f0.Compact.PackedArithmetic
