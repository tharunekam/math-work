module
prelude
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Div.Basic
public section

namespace Erdos132.DenseProjection.MarkedSpoke

/-- Digits 3 and 4 prescribe an exceptional spoke. Digit 5 selects the next
ordinary ternary digit of the free input row. -/
@[expose] def maskDigit (mask j : Nat) : Nat := mask / 8^j % 8

@[expose] def freeBefore (mask j : Nat) : Nat :=
  ((List.range j).filter fun i => decide (maskDigit mask i=5)).length

@[expose] def spoke (mask row j : Nat) : Nat :=
  let v := maskDigit mask j
  if v=5 then row / 3^(freeBefore mask j) % 3 else v

/-- Evaluate a low-digit-first upper triangular seven-site colour word. -/
@[expose] def oldColour (root i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  root / 4^(a*(13-a)/2+(b-a-1)) % 4

end Erdos132.DenseProjection.MarkedSpoke
