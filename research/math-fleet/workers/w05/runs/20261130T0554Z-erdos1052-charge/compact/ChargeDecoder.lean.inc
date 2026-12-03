/- One depth-first row contains its cut code, its cost precision, and one
   unsigned amount per sorted factor. The initial bit of each row is the
   cursor returned by the preceding decoded row. -/
private def chargeTapeBits (pos width : Nat) : Nat :=
  let i := pos / 240
  let shift := pos % 240
  let remaining := 240 - shift
  let low := (tape[i]?.getD 0) >>> shift
  if width ≤ remaining then low % 2^width else
    low + (((tape[i+1]?.getD 0) % 2^(width-remaining)) <<< remaining)

private structure CompactChargeRow where
  z : Nat
  H : Nat
  e : Nat
  budgetNum : Nat
  budgetDen : Nat
  precision : Nat
  amounts : List Nat
  nextOffset : Nat

private def chargeExponent (z : Nat) : Nat :=
  if z ≤ 127 then 7 else if z ≤ 8191 then 13 else
  if z ≤ 131071 then 17 else if z ≤ 524287 then 19 else
  if z ≤ 2147483647 then 31 else 61

private def decodeChargeRow (pos b D : Nat) (factors : List Nat) : CompactChargeRow :=
  let twoK := 6 * factors.prod
  let marginDen := twoK * 2^100
  let marginNum := (twoK-D) * 2^100 - twoK
  let H := max 8192 (max (b+1) ((64*factors.length*marginDen + marginNum-1) / marginNum))
  let code := chargeTapeBits pos 11
  let z := if code = 0 then b+1 else if code = 1 then H else (zTable[code-2]?).getD 0
  let e := chargeExponent z
  let first := max 2097153 (min H (6*z-1))
  let second := 3*(2^e-2)
  let budgetNum := marginNum*first*second - marginDen*(second+8*first)
  let budgetDen := marginDen*first*second
  let precision := chargeTapeBits (pos+11) 5
  let amounts := (List.range factors.length).map fun i => chargeTapeBits (pos+16+i*precision) precision
  ⟨z, H, e, budgetNum, budgetDen, precision, amounts, pos+16+factors.length*precision⟩

private def CompactChargeRow.units (r : CompactChargeRow) (factors : List Nat) (f : Nat) : Nat :=
  (r.amounts[factors.idxOf f]?).getD 0

private def CompactChargeRow.denominator (r : CompactChargeRow) : Nat :=
  r.budgetDen * 2^r.precision
