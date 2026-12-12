import Mathlib

/- Session sess-20261211-2255-82f0. Pure integer reconstruction arithmetic.
A reconstructed value is only data; a separate closed CheckLeaf proof is
required before any real-weight conclusion. Uncompiled draft. -/

set_option autoImplicit false

namespace E128Session82f0.Compact

abbrev IntegerMatrix := Array (Array ℤ)

def matrixEntry (a : IntegerMatrix) (i j : ℕ) : ℤ :=
  ((a[i]?.getD #[])[j]?).getD 0

/-- Integer fraction-free elimination with row pivoting. All divisions are
ordinary integer divisions; the final certificate check remains mandatory. -/
def fractionFreeEchelon (cols : ℕ) (input : IntegerMatrix) : Option IntegerMatrix := Id.run do
  let mut a := input
  let mut previous : ℤ := 1
  for k in [0:cols] do
    let mut found : Option ℕ := none
    for i in [k:a.size] do
      if found.isNone then
        if matrixEntry a i k ≠ 0 then
          found := some i
    match found with
    | none => return none
    | some pivotIndex =>
      a := a.swapIfInBounds k pivotIndex
      let pivot := matrixEntry a k k
      let pivotRow := a[k]?.getD #[]
      a := a.mapIdx fun i row =>
        if k < i then
          let left := row[k]?.getD 0
          row.mapIdx fun j value =>
            if j ≤ k then 0
            else (pivot * value - left * (pivotRow[j]?.getD 0)) / previous
        else row
      previous := pivot
  return some a

/-- Back substitution produces a common positive denominator and nonnegative
integer weights. A common gcd is removed to keep subsequent checking small. -/
def integerBacksolve (cols : ℕ) (upper : IntegerMatrix) : Option (ℕ × Array ℕ) := Id.run do
  if cols = 0 then return none
  let den := (matrixEntry upper (cols - 1) (cols - 1)).natAbs
  if den = 0 then return none
  let mut values : Array ℤ := Array.replicate cols 0
  for step in [0:cols] do
    let i := cols - 1 - step
    let mut right := (den : ℤ) * matrixEntry upper i cols
    for j in [i+1:cols] do
      right := right - matrixEntry upper i j * (values[j]?.getD 0)
    let diagonal := matrixEntry upper i i
    if diagonal = 0 ∨ right % diagonal ≠ 0 then return none
    let value := right / diagonal
    if value < 0 then return none
    values := values.mapIdx fun j old => if j = i then value else old
  let common := values.foldl (fun d value => Nat.gcd d value.natAbs) den
  if common = 0 then return none
  return some (den / common, values.map fun value => value.toNat / common)

def solveIntegerWeights (cols : ℕ) (input : IntegerMatrix) : Option (ℕ × Array ℕ) :=
  match fractionFreeEchelon cols input with
  | none => none
  | some upper => integerBacksolve cols upper

end E128Session82f0.Compact
